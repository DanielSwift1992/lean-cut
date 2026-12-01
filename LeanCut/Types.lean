import Lean

open Lean

namespace LeanCut

def version : String := "1.3.0"

def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

def trimStr (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  String.ofList (cs.reverse.dropWhile Char.isWhitespace).reverse

def takeStr (s : String) (n : Nat) : String :=
  String.ofList (s.toList.take n)

def dropStr (s : String) (n : Nat) : String :=
  String.ofList (s.toList.drop n)

def dropRightStr (s : String) (n : Nat) : String :=
  let cs := s.toList
  String.ofList (cs.take (cs.length - n))

def displayName (name : String) : String :=
  if name.startsWith "_private." then
    match name.splitOn ".0." with
    | _ :: rest :: tail =>
      let suffix := String.intercalate ".0." (rest :: tail)
      s!"[priv] {suffix}"
    | _ => name
  else
    name

structure HotSubterm where
  head : String
  subtreeNodes : Nat
  directParents : Nat
  deriving ToJson, FromJson, Inhabited

structure BinderAudit where
  name : String
  typeHead : String
  isProp : Bool
  isExplicit : Bool
  usedInType : Bool
  usedInProof : Bool
  usedInProofRaw : Bool
  directUseInProof : Bool
  forwardedTo : Array String
  deriving ToJson, FromJson, Inhabited

def BinderAudit.fmt (b : BinderAudit) : String :=
  if b.name.startsWith "inst._@" && !b.typeHead.isEmpty then
    s!"[{b.typeHead}]"
  else if !b.typeHead.isEmpty && !b.isExplicit then
    s!"{b.name}:{b.typeHead}"
  else
    b.name

structure StructFieldAudit where
  binderName : String
  binderIndex : Nat
  structName : String
  allFields : Array String
  usedFieldsInProof : Array String
  unusedFieldsInProof : Array String
  usedFieldsInType : Array String
  escapedWholeInProof : Bool
  escapedWholeInType : Bool
  forwardedTo : Array String
  deriving ToJson, FromJson, Inhabited

structure DefAudit where
  name : String
  module : String
  kind : String
  isPropDef : Bool
  isProjFn : Bool
  explicitParamCount : Nat
  liveExplicitParams : Nat
  isConstTrue : Bool
  isConstFalse : Bool
  isConstantBody : Bool
  isUnsafe : Bool
  isOpaque : Bool
  hasImplementedBy : Bool
  hasExtern : Bool
  structAudits : Array StructFieldAudit
  defConsts : Array String
  canonicalBody : String
  deriving ToJson, FromJson, Inhabited

structure TheoremAudit where
  name : String
  module : String
  kind : String
  isInstance : Bool
  isSelfIdentityGoal : Bool
  declStartLine : Option Nat := none
  declEndLine : Option Nat := none
  dagNodes : Nat
  treeNodes : Nat
  hotSubterm : Option HotSubterm
  binders : Array BinderAudit
  typeExplicitPropPremises : Array String := #[]
  unusedPropBinders : Array String
  deadBindingPropBinders : Array String
  redundantPropBinders : Array String
  jointlyDroppablePropBinders : Array String
  minimalPremiseCore : Array String
  vc111Overlap : Bool
  structAudits : Array StructFieldAudit
  usesFalseElim : Bool
  usesDecide : Bool
  usesNativeDecide : Bool
  isTrivialBody : Bool
  vacuousPremises : Bool
  vacuousCore : Array String
  tautologyGoal : Bool
  canonicalType : String
  unsafeDeps : Array String
  implementedByDeps : Array String
  externDeps : Array String
  axioms : Array String
  proofConsts : Array String
  typeConsts : Array String
  shortcutTactic : Option String := none
  shortcutDag : Nat := 0
  shortcutDroppedAxioms : Array String := #[]
  deriving ToJson, FromJson, Inhabited

structure SeamManifest where
  label : Option String := none
  modules : Array String := #[]
  entries : Array String := #[]
  claims : Array String := #[]
  refusals : Array String := #[]
  allowedPremises : Array String := #[]
  allowedEscapes : Array String := #[]
  allowedAxioms : Array String := #[]
  allowBvDecide : Bool := false
  allowNativeDecide : Bool := false
  strictBoundary : Bool := false
  deriving ToJson, FromJson, Inhabited

structure AuditOptions where
  label : String := ""
  includeAux : Bool := false
  runSemantic : Bool := true
  allowBvDecide : Bool := false
  allowNativeDecide : Bool := false
  allowedAxioms : Array String := #[]
  deriving Inhabited

structure PriceRow where
  dependency : String
  category : String
  fallsCount : Nat
  standsCount : Nat
  topLevelFalls : Array String
  deriving ToJson, FromJson, Inhabited

structure CustomAxiomHit where
  theoremName : String
  module : String
  axioms : Array String
  deriving ToJson, FromJson, Inhabited

structure TrustLeakHit where
  theoremName : String
  module : String
  leaks : Array String
  deriving ToJson, FromJson, Inhabited

structure DegenSpecHit where
  theoremName : String
  module : String
  defs : Array String
  deriving ToJson, FromJson, Inhabited

structure VacuousCoreHit where
  theoremName : String
  module : String
  core : Array String
  deriving ToJson, FromJson, Inhabited

structure RedundantHit where
  theoremName : String
  module : String
  redundant : Array String
  jointlyDroppable : Array String
  minimalCore : Array String
  vc111Overlap : Bool
  deriving ToJson, FromJson, Inhabited

structure UnusedPropHit where
  theoremName : String
  module : String
  unused : Array String
  deadBinding : Array String := #[]
  usesFalseElim : Bool := false
  isTrivialBody : Bool := false
  dagNodes : Nat := 0
  deriving ToJson, FromJson, Inhabited

structure TransitiveBinderEntry where
  binder : String
  via : Array String
  deriving ToJson, FromJson, Inhabited

structure TransitiveUnusedHit where
  theoremName : String
  module : String
  entries : Array TransitiveBinderEntry
  deriving ToJson, FromJson, Inhabited

structure UnusedStructHit where
  theoremName : String
  module : String
  binder : String
  structName : String
  used : Array String
  unused : Array String
  transitive : Bool
  dagNodes : Nat := 0
  deriving ToJson, FromJson, Inhabited

structure ShortcutProofHit where
  theoremName : String
  module : String
  tactic : String
  origDag : Nat
  shortcutDag : Nat
  droppedAxioms : Array String := #[]
  deriving ToJson, FromJson, Inhabited

structure AxiomRootEntry where
  theoremName : String
  module : String
  downstreamAffected : Nat
  shortcutDropsAxiom : Bool := false
  shortcutTactic : Option String := none
  deriving ToJson, FromJson, Inhabited

structure AxiomCutEntry where
  axiomName : String
  category : String
  totalAffected : Nat
  inheritedCount : Nat
  rootCount : Nat
  phantomRootCount : Nat := 0
  topRoots : Array AxiomRootEntry := #[]
  deriving ToJson, FromJson, Inhabited

structure AutoMutantSummary where
  defName : String
  module : String
  coveringCount : Nat
  survivedMutants : Array String := #[]
  refutedMutants : Array String := #[]
  inconclusiveMutants : Array String := #[]
  deriving ToJson, FromJson, Inhabited

structure BottleneckEntry where
  theoremName : String
  downstream : Nat
  directDependents : Nat
  rank : Nat
  deriving ToJson, FromJson, Inhabited

structure BlowupEntry where
  theoremName : String
  ratioTenths : Nat
  dagNodes : Nat
  treeNodes : Nat
  hotSubterm : Option HotSubterm
  deriving ToJson, FromJson, Inhabited

structure TheoremFingerprint where
  name : String
  module : String
  typeSha256 : String
  specDefs : Array String
  dagNodes : Nat
  treeNodes : Nat
  deriving ToJson, FromJson, Inhabited

structure DefFingerprint where
  name : String
  bodySha256 : String
  deps : Array String := #[]
  deriving ToJson, FromJson, Inhabited

structure SeamEscapeItem where
  defName : String
  module : String
  reasons : Array String
  callPath : Array String
  theorems : Array String
  deriving ToJson, FromJson, Inhabited

structure SeamBridgeItem where
  defName : String
  module : String
  theoremCount : Nat
  unconditionalCount : Nat := 0
  actingPremises : Array String := #[]
  sampleTheorems : Array String
  callPath : Array String
  deriving ToJson, FromJson, Inhabited

structure SeamUncoveredItem where
  defName : String
  module : String
  callPath : Array String
  deriving ToJson, FromJson, Inhabited

structure SeamDisconnectedItem where
  theoremName : String
  module : String
  unreachableDefs : Array String
  deriving ToJson, FromJson, Inhabited

structure SeamParametricItem where
  theoremName : String
  module : String
  parametricDefs : Array String
  deriving ToJson, FromJson, Inhabited

structure SeamClaimStatus where
  claim : String
  status : String
  unconditional : Bool := true
  actingPremises : Array String := #[]
  detail : String
  deriving ToJson, FromJson, Inhabited

structure SeamRefusalStatus where
  targetDef : String
  badDef : String
  status : String
  bypassedTheorems : Array String
  detail : String
  deriving ToJson, FromJson, Inhabited

structure SeamReport where
  verdict : String
  entries : Array String
  missingEntries : Array String
  failReasons : Array String
  warnReasons : Array String
  reachableExecDefs : Nat
  skippedProjFns : Nat
  verifiedCount : Nat
  declaredPremiseCount : Nat
  trustEscapeCount : Nat
  uncoveredCount : Nat
  disconnectedCount : Nat
  parametricCount : Nat
  coverageTenths : Nat
  trustEscapes : Array SeamEscapeItem
  verifiedDefs : Array SeamBridgeItem
  declaredPremises : Array SeamUncoveredItem
  uncoveredDefs : Array SeamUncoveredItem
  disconnectedSpecs : Array SeamDisconnectedItem
  parametricSpecs : Array SeamParametricItem
  claimStatuses : Array SeamClaimStatus
  refusalStatuses : Array SeamRefusalStatus := #[]
  autoMutantChecks : Array AutoMutantSummary := #[]
  strictBoundary : Bool := false
  allowedPremises : Array String := #[]
  allowedEscapes : Array String := #[]
  deriving ToJson, FromJson, Inhabited

structure AxiomCount where
  axiomName : String
  count : Nat
  deriving ToJson, FromJson, Inhabited

structure AuditResult where
  schema : String := "lean-cut-certificate/v7"
  label : String
  verdict : String
  certificateSha256 : String
  failReasons : Array String
  warnReasons : Array String
  rawItemCount : Nat
  theoremCount : Nat
  defCount : Nat
  opaqueCount : Nat
  declaredAxiomCount : Nat
  axiomFootprint : Array AxiomCount
  priceLedger : Array PriceRow
  axiomCut : Array AxiomCutEntry := #[]
  sorryHits : Array String
  customAxiomHits : Array CustomAxiomHit
  nativeDecideHits : Array String
  bvDecideHits : Array String
  trustLeakHits : Array TrustLeakHit
  degenSpecHits : Array DegenSpecHit
  semanticVacuousHits : Array VacuousCoreHit
  semanticTautologyHits : Array String
  semanticRedundantHits : Array RedundantHit
  selfIdentityHits : Array String
  falseElimUnusedHits : Array UnusedPropHit
  unusedExplicitProp : Array UnusedPropHit
  transitiveUnusedExplicitProp : Array TransitiveUnusedHit
  unusedImplicitProp : Array UnusedPropHit
  transitiveUnusedImplicitProp : Array TransitiveUnusedHit
  unusedInstanceProp : Array UnusedPropHit
  structFieldHits : Array UnusedStructHit
  shortcutProofHits : Array ShortcutProofHit := #[]
  totalDag : Nat
  totalTree : Nat
  globalRatioTenths : Nat
  internalEdges : Nat
  sccRings : Nat
  maxRank : Nat
  rootCount : Nat
  isolatedCount : Nat
  topBlowups : Array BlowupEntry
  topBottlenecks : Array BottleneckEntry
  theoremFingerprints : Array TheoremFingerprint
  defFingerprints : Array DefFingerprint
  seam : Option SeamReport := none
  deriving ToJson, FromJson, Inhabited

structure DiffItem where
  tag : String
  detail : String
  deriving ToJson, FromJson, Inhabited

structure DiffReport where
  verdict : String
  baseLabel : String
  headLabel : String
  baseSha256 : String
  headSha256 : String
  addedTheorems : Array String
  removedTheorems : Array String
  regressions : Array DiffItem
  warnings : Array DiffItem
  improvements : Array DiffItem
  deriving ToJson, FromJson, Inhabited

def fmtTenths (t : Nat) : String :=
  s!"{t / 10}.{t % 10}"

end LeanCut
