import Lean
import LeanCut.Types
import LeanCut.Hash
import LeanCut.Kernel

namespace LeanCut.Graph

private def stdAxioms : Array String := #["propext", "Classical.choice", "Quot.sound"]
private def compilerAxioms : Array String := #["Lean.ofReduceBool", "Lean.trustCompiler"]

def isBvDecideAxiom (ax : String) : Bool :=
  hasSubstr ax "._native.bv_decide."

def isNativeDecideAxiom (ax : String) : Bool :=
  compilerAxioms.contains ax || hasSubstr ax "._native.native_decide."

def isCompilerAxiom (ax : String) : Bool :=
  isNativeDecideAxiom ax || isBvDecideAxiom ax

private def parseSlotTag (tag : String) : Option (String × Nat) :=
  let parts := tag.splitOn "#"
  if parts.length < 2 then none
  else
    let idxStr := parts.getLast!
    let nameStr := String.intercalate "#" parts.dropLast
    match idxStr.toNat? with
    | some n => some (nameStr, n)
    | none => none

private def dedupSort (xs : Array String) : Array String := Id.run do
  let sorted := xs.qsort (· < ·)
  let mut out : Array String := #[]
  for x in sorted do
    if out.isEmpty || out.back! != x then
      out := out.push x
  return out

private def categoryOrder (cat : String) : Nat :=
  match cat with
  | "sorry" => 0
  | "custom_axiom" => 1
  | "runtime_escape" => 2
  | "native_decide" => 3
  | "bv_decide" => 4
  | "standard" => 5
  | _ => 6

private def tarjanSCC (nodes : Array String) (adj : Std.HashMap String (Array String))
    : Array (Array String) := Id.run do
  let mut indexCounter : Nat := 0
  let mut stack : Array String := #[]
  let mut onStack : Std.HashSet String := {}
  let mut idxMap : Std.HashMap String Nat := {}
  let mut lowMap : Std.HashMap String Nat := {}
  let mut sccs : Array (Array String) := #[]

  -- Iterative Tarjan DFS to avoid stack overflow on deep theorem chains
  for start in nodes do
    if idxMap.contains start then continue
    let mut callStack : Array (String × Nat) := #[(start, 0)]
    idxMap := idxMap.insert start indexCounter
    lowMap := lowMap.insert start indexCounter
    indexCounter := indexCounter + 1
    stack := stack.push start
    onStack := onStack.insert start

    while !callStack.isEmpty do
      let (v, edgeIdx) := callStack.back!
      let nbrs := adj.getD v #[]
      if edgeIdx < nbrs.size then
        callStack := callStack.set! (callStack.size - 1) (v, edgeIdx + 1)
        let w := nbrs[edgeIdx]!
        if !idxMap.contains w then
          idxMap := idxMap.insert w indexCounter
          lowMap := lowMap.insert w indexCounter
          indexCounter := indexCounter + 1
          stack := stack.push w
          onStack := onStack.insert w
          callStack := callStack.push (w, 0)
        else if onStack.contains w then
          let lv := lowMap.getD v 0
          let iw := idxMap.getD w 0
          if iw < lv then
            lowMap := lowMap.insert v iw
      else
        callStack := callStack.pop
        if !callStack.isEmpty then
          let (parent, _) := callStack.back!
          let lp := lowMap.getD parent 0
          let lv := lowMap.getD v 0
          if lv < lp then
            lowMap := lowMap.insert parent lv
        if lowMap.getD v 0 == idxMap.getD v 0 then
          let mut comp : Array String := #[]
          while !stack.isEmpty do
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.erase w
            comp := comp.push w
            if w == v then break
          sccs := sccs.push comp
  return sccs

def analyze (extracted : Kernel.ExtractedKernel) (opts : AuditOptions) : AuditResult := Id.run do
  let thms := extracted.theorems.qsort (fun a b => a.name < b.name)
  let defs := extracted.defs.qsort (fun a b => a.name < b.name)
  let opaques := extracted.opaques
  let axiomsDecl := extracted.declaredAxioms
  let allowedAxSet : Std.HashSet String := opts.allowedAxioms.foldl (·.insert ·) {}

  -- Index degenerate definitions (Level 1)
  let mut degenDefs : Std.HashMap String (Array String) := {}
  for d in defs do
    let mut reasons : Array String := #[]
    if d.isConstTrue then
      reasons := reasons.push "collapsed-True"
    else if d.isConstFalse then
      reasons := reasons.push "collapsed-False"
    else if d.isConstantBody && d.explicitParamCount > 0 then
      reasons := reasons.push s!"ignores-all-{d.explicitParamCount}-params"
    if !reasons.isEmpty then
      degenDefs := degenDefs.insert d.name reasons

  -- Level 1
  let mut sorryHits : Array String := #[]
  let mut nativeDecideHits : Array String := #[]
  let mut bvDecideHits : Array String := #[]
  let mut customAxHits : Array CustomAxiomHit := #[]
  let mut trustLeakHits : Array TrustLeakHit := #[]
  let mut degenSpecHits : Array DegenSpecHit := #[]
  let mut semVacHits : Array VacuousCoreHit := #[]
  let mut semTautHits : Array String := #[]
  let mut semRedHits : Array RedundantHit := #[]
  let mut selfIdHits : Array String := #[]
  let mut axCountMap : Std.HashMap String Nat := {}

  for r in thms do
    for a in r.axioms do
      axCountMap := axCountMap.insert a (axCountMap.getD a 0 + 1)
    if r.axioms.contains "sorryAx" then
      sorryHits := sorryHits.push r.name
    if r.axioms.any isNativeDecideAxiom then
      nativeDecideHits := nativeDecideHits.push r.name
    if r.axioms.any isBvDecideAxiom then
      bvDecideHits := bvDecideHits.push r.name
    let extraAx := r.axioms.filter fun a =>
      !stdAxioms.contains a && a != "sorryAx" && !isCompilerAxiom a && !allowedAxSet.contains a
    if !extraAx.isEmpty then
      customAxHits := customAxHits.push { theoremName := r.name, module := r.module, axioms := extraAx }

    let mut leaks : Array String := #[]
    if !r.unsafeDeps.isEmpty then
      leaks := leaks.push s!"unsafe={r.unsafeDeps.toList}"
    if !r.implementedByDeps.isEmpty then
      leaks := leaks.push s!"implemented_by={r.implementedByDeps.toList}"
    if !r.externDeps.isEmpty then
      leaks := leaks.push s!"extern={r.externDeps.toList}"
    if !leaks.isEmpty then
      trustLeakHits := trustLeakHits.push { theoremName := r.name, module := r.module, leaks := leaks }

    let mut badDefs : Array String := #[]
    for tc in r.typeConsts do
      if let some rs := degenDefs[tc]? then
        badDefs := badDefs.push s!"{displayName tc}({String.intercalate "," rs.toList})"
    if !badDefs.isEmpty then
      degenSpecHits := degenSpecHits.push { theoremName := r.name, module := r.module, defs := badDefs }

    if r.vacuousPremises then
      semVacHits := semVacHits.push { theoremName := r.name, module := r.module, core := r.vacuousCore }
    if r.tautologyGoal then
      semTautHits := semTautHits.push r.name
    if !r.redundantPropBinders.isEmpty then
      semRedHits := semRedHits.push {
        theoremName := r.name
        module := r.module
        redundant := r.redundantPropBinders
        jointlyDroppable := if r.jointlyDroppablePropBinders.isEmpty then r.redundantPropBinders else r.jointlyDroppablePropBinders
        minimalCore := r.minimalPremiseCore
        vc111Overlap := r.vc111Overlap
      }
    if r.isSelfIdentityGoal && !r.isInstance then
      let shortLow := ((r.name.splitOn ".").getLastD "").toLower
      if !hasSubstr shortLow "refl" && !hasSubstr shortLow "rfl" && !hasSubstr shortLow "trivial" then
        selfIdHits := selfIdHits.push r.name

  -- Level 2a: Whole-graph transitive Prop binder liveness fixpoint (O(V + E))
  -- Theorems that already depend on `sorryAx` are caught at Level 1 (`sorryHits`);
  -- treat their slots as live/escaped in Level 2 so unfinished `sorry` bodies do not
  -- flood binder/struct-field audits or taint callers forwarding into them.
  let sorrySet : Std.HashSet String := sorryHits.foldl (·.insert ·) {}

  let mut binderSlots : Std.HashMap (String × Nat) BinderAudit := {}
  for r in thms do
    for idx in [:r.binders.size] do
      binderSlots := binderSlots.insert (r.name, idx) r.binders[idx]!

  let mut liveSlots : Std.HashSet (String × Nat) := {}
  let mut revPropFwd : Std.HashMap (String × Nat) (Array (String × Nat)) := {}

  for ((tname, idx), b) in binderSlots.toList do
    if sorrySet.contains tname || b.usedInType || b.directUseInProof then
      liveSlots := liveSlots.insert (tname, idx)
    else if b.usedInProof then
      if b.forwardedTo.isEmpty then
        liveSlots := liveSlots.insert (tname, idx)
      else
        for tag in b.forwardedTo do
          match parseSlotTag tag with
          | some tgt =>
            if !binderSlots.contains tgt then
              liveSlots := liveSlots.insert (tname, idx)
            else
              let prev := revPropFwd.getD tgt #[]
              revPropFwd := revPropFwd.insert tgt (prev.push (tname, idx))
          | none =>
            liveSlots := liveSlots.insert (tname, idx)

  let mut queue : Array (String × Nat) := liveSlots.toList.toArray
  while !queue.isEmpty do
    let cur := queue.back!
    queue := queue.pop
    for src in revPropFwd.getD cur #[] do
      if !liveSlots.contains src then
        liveSlots := liveSlots.insert src
        queue := queue.push src

  let mut unusedExpProp : Array UnusedPropHit := #[]
  let mut transUnusedExpProp : Array TransitiveUnusedHit := #[]
  let mut unusedImpProp : Array UnusedPropHit := #[]
  let mut transUnusedImpProp : Array TransitiveUnusedHit := #[]
  let mut unusedInstProp : Array UnusedPropHit := #[]
  let mut falseElimUnused : Array UnusedPropHit := #[]

  for r in thms do
    if sorrySet.contains r.name then continue
    let mut expUp : Array String := #[]
    let mut impUp : Array String := #[]
    let mut transExp : Array TransitiveBinderEntry := #[]
    let mut transImp : Array TransitiveBinderEntry := #[]
    for idx in [:r.binders.size] do
      let b := r.binders[idx]!
      if !b.isProp || b.usedInType then continue
      if !b.usedInProof then
        if b.isExplicit then expUp := expUp.push b.fmt
        else impUp := impUp.push b.fmt
      else if !liveSlots.contains (r.name, idx) then
        let via := dedupSort <| b.forwardedTo.filterMap fun tag =>
          (parseSlotTag tag).map (·.1)
        let entry : TransitiveBinderEntry := { binder := b.fmt, via := via }
        if b.isExplicit then transExp := transExp.push entry
        else if !r.isInstance then transImp := transImp.push entry
    if !expUp.isEmpty then
      let hit : UnusedPropHit := {
        theoremName := r.name
        module := r.module
        unused := expUp
        deadBinding := r.deadBindingPropBinders
        usesFalseElim := r.usesFalseElim
        isTrivialBody := r.isTrivialBody
        dagNodes := r.dagNodes
      }
      unusedExpProp := unusedExpProp.push hit
      if r.usesFalseElim then
        falseElimUnused := falseElimUnused.push hit
    if !impUp.isEmpty then
      let hit : UnusedPropHit := {
        theoremName := r.name
        module := r.module
        unused := impUp
        dagNodes := r.dagNodes
      }
      if r.isInstance then unusedInstProp := unusedInstProp.push hit
      else unusedImpProp := unusedImpProp.push hit
    if !transExp.isEmpty then
      transUnusedExpProp := transUnusedExpProp.push {
        theoremName := r.name, module := r.module, entries := transExp
      }
    if !transImp.isEmpty then
      transUnusedImpProp := transUnusedImpProp.push {
        theoremName := r.name, module := r.module, entries := transImp
      }

  -- Level 2b: Whole-graph transitive structure field projection fixpoint across theorems AND defs
  let mut structSlots : Std.HashMap (String × Nat) StructFieldAudit := {}
  for r in thms do
    for sa in r.structAudits do
      structSlots := structSlots.insert (r.name, sa.binderIndex) sa
  for d in defs do
    for sa in d.structAudits do
      structSlots := structSlots.insert (d.name, sa.binderIndex) sa

  let mut effUsed : Std.HashMap (String × Nat) (Std.HashSet String) := {}
  let mut effEsc : Std.HashMap (String × Nat) Bool := {}
  let mut structFwd : Std.HashMap (String × Nat) (Array (String × Nat)) := {}

  for (key, sa) in structSlots.toList do
    let usedSet := sa.usedFieldsInProof.foldl (·.insert ·) {}
    effUsed := effUsed.insert key usedSet
    let mut esc := sorrySet.contains key.1 || sa.escapedWholeInProof
    let mut validTgts : Array (String × Nat) := #[]
    for tag in sa.forwardedTo do
      match parseSlotTag tag with
      | some tgt =>
        match structSlots[tgt]? with
        | some tgtSa =>
          if tgtSa.structName != sa.structName then esc := true
          else validTgts := validTgts.push tgt
        | none => esc := true
      | none => esc := true
    effEsc := effEsc.insert key esc
    structFwd := structFwd.insert key validTgts

  let structKeys := structFwd.toList
  let mut changed := true
  while changed do
    changed := false
    for (key, tgts) in structKeys do
      for tgt in tgts do
        if effEsc.getD tgt true && !effEsc.getD key true then
          effEsc := effEsc.insert key true
          changed := true
        let mut curSet := effUsed.getD key {}
        let before := curSet.size
        for f in (effUsed.getD tgt {}).toList do
          curSet := curSet.insert f
        if curSet.size > before then
          effUsed := effUsed.insert key curSet
          changed := true

  let mut structFieldHits : Array UnusedStructHit := #[]
  for r in thms do
    if sorrySet.contains r.name then continue
    for sa in r.structAudits do
      let key := (r.name, sa.binderIndex)
      let esc := effEsc.getD key sa.escapedWholeInProof
      let usedSet := effUsed.getD key (sa.usedFieldsInProof.foldl (·.insert ·) {})
      let unusedList := sa.allFields.filter fun f => !usedSet.contains f
      if !esc && !unusedList.isEmpty then
        structFieldHits := structFieldHits.push {
          theoremName := r.name
          module := r.module
          binder := sa.binderName
          structName := sa.structName
          used := sa.allFields.filter fun f => usedSet.contains f
          unused := unusedList
          transitive := !sa.forwardedTo.isEmpty
          dagNodes := r.dagNodes
        }

  -- Level 3: SW10 + EF12 Cut Skeleton
  let mut totalDag : Nat := 0
  let mut totalTree : Nat := 0
  let mut thmSet : Std.HashSet String := {}
  for r in thms do
    totalDag := totalDag + r.dagNodes
    totalTree := totalTree + r.treeNodes
    thmSet := thmSet.insert r.name
  let globalRatioTenths := (totalTree * 10) / max 1 totalDag

  let mut deps : Std.HashMap String (Array String) := {}
  let mut revDeps : Std.HashMap String (Array String) := {}
  let mut internalEdges : Nat := 0
  for r in thms do
    let mut seenD : Std.HashSet String := {}
    let mut dArr : Array String := #[]
    for c in r.proofConsts do
      if thmSet.contains c && c != r.name && !seenD.contains c then
        seenD := seenD.insert c
        dArr := dArr.push c
        let prev := revDeps.getD c #[]
        revDeps := revDeps.insert c (prev.push r.name)
        internalEdges := internalEdges + 1
    deps := deps.insert r.name dArr

  let thmNames := thms.map (·.name)
  let sccs := tarjanSCC thmNames deps
  let nontrivialRings := sccs.filter fun c => c.size > 1

  -- Bottom-up rank (in topological order from SCCs when acyclic)
  let mut rankMap : Std.HashMap String Nat := {}
  let mut maxRank : Nat := 0
  if nontrivialRings.isEmpty then
    -- Tarjan emits SCCs in reverse topological order (callees before callers)
    for comp in sccs do
      for u in comp do
        let ds := deps.getD u #[]
        let mut rnk : Nat := 0
        for v in ds do
          let vr := rankMap.getD v 0 + 1
          if vr > rnk then rnk := vr
        rankMap := rankMap.insert u rnk
        if rnk > maxRank then maxRank := rnk

  let mut transDepCount : Std.HashMap String Nat := {}
  let mut rootNames : Std.HashSet String := {}
  let mut isolatedCount : Nat := 0
  for v in thmNames do
    let rvs := revDeps.getD v #[]
    if rvs.isEmpty then
      rootNames := rootNames.insert v
      if (deps.getD v #[]).isEmpty then
        isolatedCount := isolatedCount + 1
    let mut seen : Std.HashSet String := {}
    let mut q : Array String := rvs
    while !q.isEmpty do
      let cur := q.back!
      q := q.pop
      if !seen.contains cur then
        seen := seen.insert cur
        for nxt in revDeps.getD cur #[] do
          if !seen.contains nxt then q := q.push nxt
    transDepCount := transDepCount.insert v seen.size

  -- Price Ledger: "What stands if you drop X"
  let mut depToFallen : Std.HashMap (String × String) (Array String) := {}
  for r in thms do
    let mut keys : Array (String × String) := #[]
    for a in r.axioms do
      let cat :=
        if a == "sorryAx" then "sorry"
        else if isNativeDecideAxiom a then "native_decide"
        else if isBvDecideAxiom a then "bv_decide"
        else if stdAxioms.contains a then "standard"
        else "custom_axiom"
      keys := keys.push (a, cat)
    for u in r.unsafeDeps do
      keys := keys.push (s!"unsafe:{displayName u}", "runtime_escape")
    for u in r.implementedByDeps do
      keys := keys.push (s!"implemented_by:{displayName u}", "runtime_escape")
    for u in r.externDeps do
      keys := keys.push (s!"extern:{displayName u}", "runtime_escape")
    let mut seenKeys : Std.HashSet (String × String) := {}
    for k in keys do
      if !seenKeys.contains k then
        seenKeys := seenKeys.insert k
        let prev := depToFallen.getD k #[]
        depToFallen := depToFallen.insert k (prev.push r.name)

  let mut priceRows : Array PriceRow := #[]
  for ((depName, cat), fallen) in depToFallen.toList do
    let topFalls := (fallen.filter fun t => rootNames.contains t).qsort (· < ·)
    priceRows := priceRows.push {
      dependency := depName
      category := cat
      fallsCount := fallen.size
      standsCount := thms.size - fallen.size
      topLevelFalls := topFalls.extract 0 (min 5 topFalls.size)
    }
  priceRows := priceRows.qsort fun a b =>
    let ca := categoryOrder a.category
    let cb := categoryOrder b.category
    if ca != cb then ca < cb
    else if a.fallsCount != b.fallsCount then a.fallsCount > b.fallsCount
    else a.dependency < b.dependency

  -- Axiom Cut: locate local axiom-introducing root bottlenecks & phantom cascades
  -- Traverse both direct theorem->theorem edges AND indirect theorem->def/opaque->theorem edges!
  let mut defConstMap : Std.HashMap String (Array String) := {}
  for d in defs do
    defConstMap := defConstMap.insert d.name d.defConsts
  for o in opaques do
    defConstMap := defConstMap.insert o.name o.defConsts

  let mut effDeps : Std.HashMap String (Array String) := {}
  let mut effRevDeps : Std.HashMap String (Array String) := {}
  for r in thms do
    let mut seenThm : Std.HashSet String := {}
    let mut seenDef : Std.HashSet String := {}
    let mut dStack : Array String := #[]
    let mut tArr : Array String := #[]
    for c in r.proofConsts do
      if thmSet.contains c && c != r.name && !seenThm.contains c then
        seenThm := seenThm.insert c
        tArr := tArr.push c
      else if defConstMap.contains c && !seenDef.contains c then
        seenDef := seenDef.insert c
        dStack := dStack.push c
    while !dStack.isEmpty do
      let curD := dStack.back!
      dStack := dStack.pop
      for c in defConstMap.getD curD #[] do
        if thmSet.contains c && c != r.name && !seenThm.contains c then
          seenThm := seenThm.insert c
          tArr := tArr.push c
        else if defConstMap.contains c && !seenDef.contains c then
          seenDef := seenDef.insert c
          dStack := dStack.push c
    effDeps := effDeps.insert r.name tArr
    for d in tArr do
      effRevDeps := effRevDeps.insert d ((effRevDeps.getD d #[]).push r.name)

  let mut axiomCutEntries : Array AxiomCutEntry := #[]
  for row in priceRows do
    if row.category == "runtime_escape" then continue
    let axName := row.dependency
    let mut hasAx : Std.HashSet String := {}
    for r in thms do
      if r.axioms.contains axName then
        hasAx := hasAx.insert r.name
    if hasAx.isEmpty then continue
    let mut roots : Array AxiomRootEntry := #[]
    let mut phantomCnt : Nat := 0
    for r in thms do
      if !hasAx.contains r.name then continue
      let ds := effDeps.getD r.name #[]
      if !(ds.any fun d => hasAx.contains d) then
        -- Local axiom root: introduces `axName` without inheriting it from another target theorem
        let mut seen : Std.HashSet String := {}
        let mut q : Array String := effRevDeps.getD r.name #[]
        while !q.isEmpty do
          let cur := q.back!
          q := q.pop
          if !seen.contains cur && hasAx.contains cur then
            seen := seen.insert cur
            for nxt in effRevDeps.getD cur #[] do
              if !seen.contains nxt then q := q.push nxt
        let drops := r.shortcutDroppedAxioms.contains axName
        if drops then phantomCnt := phantomCnt + 1
        roots := roots.push {
          theoremName := r.name
          module := r.module
          downstreamAffected := seen.size
          shortcutDropsAxiom := drops
          shortcutTactic := if drops then r.shortcutTactic else none
        }
    let sortedRoots := roots.qsort fun a b =>
      if a.shortcutDropsAxiom != b.shortcutDropsAxiom then a.shortcutDropsAxiom
      else if a.downstreamAffected != b.downstreamAffected then a.downstreamAffected > b.downstreamAffected
      else a.theoremName < b.theoremName
    axiomCutEntries := axiomCutEntries.push {
      axiomName := axName
      category := row.category
      totalAffected := hasAx.size
      inheritedCount := hasAx.size - roots.size
      rootCount := roots.size
      phantomRootCount := phantomCnt
      topRoots := sortedRoots.extract 0 (min 6 sortedRoots.size)
    }

  -- Top blowups & bottlenecks
  let topBlowupsAll : Array BlowupEntry :=
    (thms.filterMap fun r =>
      if r.dagNodes >= 50 then
        some ({
          theoremName := r.name
          ratioTenths := (r.treeNodes * 10) / max 1 r.dagNodes
          dagNodes := r.dagNodes
          treeNodes := r.treeNodes
          hotSubterm := r.hotSubterm
        } : BlowupEntry)
      else none).qsort (fun a b =>
        if a.ratioTenths != b.ratioTenths then a.ratioTenths > b.ratioTenths
        else a.theoremName < b.theoremName)
  let topBlowups := topBlowupsAll.extract 0 (min 8 topBlowupsAll.size)

  let topBottlenecksAll : Array BottleneckEntry :=
    (thmNames.filterMap fun v =>
      let cnt := transDepCount.getD v 0
      if cnt > 0 then
        some ({
          theoremName := v
          downstream := cnt
          directDependents := (revDeps.getD v #[]).size
          rank := rankMap.getD v 0
        } : BottleneckEntry)
      else none).qsort (fun a b =>
        if a.downstream != b.downstream then a.downstream > b.downstream
        else a.theoremName < b.theoremName)
  let topBottlenecks := topBottlenecksAll.extract 0 (min 10 topBottlenecksAll.size)

  let mut shortcutProofHits : Array ShortcutProofHit := #[]
  for r in thms do
    if let some tac := r.shortcutTactic then
      shortcutProofHits := shortcutProofHits.push {
        theoremName := r.name
        module := r.module
        tactic := tac
        origDag := r.dagNodes
        shortcutDag := r.shortcutDag
        droppedAxioms := r.shortcutDroppedAxioms
      }
  let shortcutProofHitsSorted := shortcutProofHits.qsort fun a b =>
    if a.droppedAxioms.size != b.droppedAxioms.size then a.droppedAxioms.size > b.droppedAxioms.size
    else if a.origDag != b.origDag then a.origDag > b.origDag
    else a.theoremName < b.theoremName

  -- Gate verdict
  let mut failReasons : Array String := #[]
  let mut warnReasons : Array String := #[]
  if !sorryHits.isEmpty then
    failReasons := failReasons.push s!"{sorryHits.size} sorryAx leak(s)"
  if !customAxHits.isEmpty then
    failReasons := failReasons.push s!"{customAxHits.size} custom axiom use(s)"
  if !nativeDecideHits.isEmpty && !opts.allowNativeDecide then
    failReasons := failReasons.push s!"{nativeDecideHits.size} native_decide/trustCompiler use(s)"
  if !bvDecideHits.isEmpty && !opts.allowBvDecide then
    failReasons := failReasons.push s!"{bvDecideHits.size} bv_decide native axiom use(s)"
  if !trustLeakHits.isEmpty then
    failReasons := failReasons.push s!"{trustLeakHits.size} unsafe/@[implemented_by]/@[extern] leak(s)"
  if !degenSpecHits.isEmpty then
    failReasons := failReasons.push s!"{degenSpecHits.size} theorem(s) using collapsed/degenerate spec def"
  if !semVacHits.isEmpty then
    failReasons := failReasons.push s!"{semVacHits.size} theorem(s) with semantically vacuous premises"
  if !semTautHits.isEmpty then
    failReasons := failReasons.push s!"{semTautHits.size} theorem(s) with tautological goal (holds without Prop premises)"
  if !semRedHits.isEmpty then
    failReasons := failReasons.push s!"{semRedHits.size} theorem(s) with semantically redundant Prop hypothesis"
  if !unusedExpProp.isEmpty then
    failReasons := failReasons.push s!"{unusedExpProp.size} theorem(s) with unused explicit Prop hypothesis"
  if !transUnusedExpProp.isEmpty then
    failReasons := failReasons.push s!"{transUnusedExpProp.size} theorem(s) with transitively unused explicit Prop hypothesis"

  if !unusedImpProp.isEmpty then
    warnReasons := warnReasons.push s!"{unusedImpProp.size} theorem(s) with unused Prop typeclass binder"
  if !transUnusedImpProp.isEmpty then
    warnReasons := warnReasons.push s!"{transUnusedImpProp.size} theorem(s) with transitively unused Prop typeclass binder"
  if !selfIdHits.isEmpty then
    warnReasons := warnReasons.push s!"{selfIdHits.size} theorem(s) with syntactic self-identity goal (e = e / e ↔ e / True)"
  if !structFieldHits.isEmpty then
    warnReasons := warnReasons.push s!"{structFieldHits.size} struct binder(s) with unused fields in proof"
  if !shortcutProofHitsSorted.isEmpty then
    warnReasons := warnReasons.push s!"{shortcutProofHitsSorted.size} theorem(s) with direct shorter/axiom-lighter proof (SHORTCUT-PROOF)"
  if !bvDecideHits.isEmpty && opts.allowBvDecide then
    warnReasons := warnReasons.push s!"{bvDecideHits.size} bv_decide use(s) (allowed by policy)"
  if !nativeDecideHits.isEmpty && opts.allowNativeDecide then
    warnReasons := warnReasons.push s!"{nativeDecideHits.size} native_decide use(s) (allowed by policy)"

  let verdict := if !failReasons.isEmpty then "FAIL" else if !warnReasons.isEmpty then "WARN" else "PASS"

  -- Alpha-invariant & universe-invariant DAG fingerprints + compact def-edge graph (O(V + E))
  let allDefLike := (defs ++ opaques).qsort (fun a b => a.name < b.name)
  let mut defSet : Std.HashSet String := {}
  for d in allDefLike do
    if !d.canonicalBody.isEmpty then
      defSet := defSet.insert d.name

  let mut defFps : Array DefFingerprint := #[]
  for d in allDefLike do
    if !d.canonicalBody.isEmpty then
      let localDeps := dedupSort <| d.defConsts.filter fun c => c != d.name && defSet.contains c
      defFps := defFps.push { name := d.name, bodySha256 := d.canonicalBody, deps := localDeps }

  let mut thmFps : Array TheoremFingerprint := #[]
  for r in thms do
    let typeHash := r.canonicalType
    let specDefs := dedupSort <| r.typeConsts.filter fun c => defSet.contains c
    thmFps := thmFps.push {
      name := r.name
      module := r.module
      typeSha256 := typeHash
      specDefs := specDefs
      dagNodes := r.dagNodes
      treeNodes := r.treeNodes
    }

  let axFootprint :=
    (axCountMap.toList.toArray.map fun (k, v) => { axiomName := k, count := v : AxiomCount })
      |>.qsort (fun a b => if a.count != b.count then a.count > b.count else a.axiomName < b.axiomName)

  -- Sort Level 2 hits deterministically (most unused / largest DAG first)
  let unusedExpPropSorted := unusedExpProp.qsort fun a b =>
    if a.unused.size != b.unused.size then a.unused.size > b.unused.size
    else if a.dagNodes != b.dagNodes then a.dagNodes > b.dagNodes
    else a.theoremName < b.theoremName
  let unusedImpPropSorted := unusedImpProp.qsort fun a b =>
    if a.unused.size != b.unused.size then a.unused.size > b.unused.size
    else if a.dagNodes != b.dagNodes then a.dagNodes > b.dagNodes
    else a.theoremName < b.theoremName
  let structFieldHitsSorted := structFieldHits.qsort fun a b =>
    if a.unused.size != b.unused.size then a.unused.size > b.unused.size
    else if a.dagNodes != b.dagNodes then a.dagNodes > b.dagNodes
    else a.theoremName < b.theoremName

  let raw : AuditResult := {
    label := opts.label
    verdict := verdict
    certificateSha256 := ""
    failReasons := failReasons
    warnReasons := warnReasons
    rawItemCount := extracted.rawItemCount
    theoremCount := thms.size
    defCount := defs.size
    opaqueCount := opaques.size
    declaredAxiomCount := axiomsDecl.size
    axiomFootprint := axFootprint
    priceLedger := priceRows
    axiomCut := axiomCutEntries
    sorryHits := sorryHits
    customAxiomHits := customAxHits
    nativeDecideHits := nativeDecideHits
    bvDecideHits := bvDecideHits
    trustLeakHits := trustLeakHits
    degenSpecHits := degenSpecHits
    semanticVacuousHits := semVacHits
    semanticTautologyHits := semTautHits
    semanticRedundantHits := semRedHits
    selfIdentityHits := selfIdHits
    falseElimUnusedHits := falseElimUnused
    unusedExplicitProp := unusedExpPropSorted
    transitiveUnusedExplicitProp := transUnusedExpProp
    unusedImplicitProp := unusedImpPropSorted
    transitiveUnusedImplicitProp := transUnusedImpProp
    unusedInstanceProp := unusedInstProp
    structFieldHits := structFieldHitsSorted
    shortcutProofHits := shortcutProofHitsSorted
    totalDag := totalDag
    totalTree := totalTree
    globalRatioTenths := globalRatioTenths
    internalEdges := internalEdges
    sccRings := nontrivialRings.size
    maxRank := maxRank
    rootCount := rootNames.size
    isolatedCount := isolatedCount
    topBlowups := topBlowups
    topBottlenecks := topBottlenecks
    theoremFingerprints := thmFps
    defFingerprints := defFps
  }
  return { raw with certificateSha256 := Hash.sha256 (Lean.toJson raw).compress }

/-- Deterministic 256-bit SHA-256 over the full canonical JSON report (including `defFingerprints` and `seam`). -/
def computeCertificateSha256 (res : AuditResult) : String :=
  Hash.sha256 (Lean.toJson { res with certificateSha256 := "" }).compress

def withComputedCertificateSha256 (res : AuditResult) : AuditResult :=
  { res with certificateSha256 := computeCertificateSha256 res }

end LeanCut.Graph
