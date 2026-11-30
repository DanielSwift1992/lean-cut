import Lean
import LeanCut.Types
import LeanCut.Kernel
import LeanCut.Graph

open Lean

namespace LeanCut.Weaken

private def resolveModuleFile (projectDir : System.FilePath) (modName : String)
    : IO (Option System.FilePath) := do
  let parts := modName.splitOn "."
  let buildPath (base : System.FilePath) : System.FilePath := Id.run do
    let mut p := base
    for part in parts.dropLast do
      p := p / part
    return p / s!"{parts.getLastD modName}.lean"
  let cand := buildPath projectDir
  if ← cand.pathExists then return some cand
  let srcCand := buildPath (projectDir / "src")
  if ← srcCand.pathExists then return some srcCand
  return none

private def classVariants (classFull : String) : Array String := Id.run do
  let parts := classFull.splitOn "."
  let mut out : Array String := #[]
  for i in [:parts.length] do
    out := out.push (String.intercalate "." (parts.drop i))
  return out

/-- Extract the head class name from bracket inner text, handling both `[Class (α : Type)]`
    and `[instName : Class α]` without being fooled by `:` inside parentheses. -/
private def extractBracketClassHead (inner : String) : String := Id.run do
  let chars := inner.toList.toArray
  let mut depth : Nat := 0
  let mut topColonIdx : Option Nat := none
  for i in [:chars.size] do
    let c := chars[i]!
    if c == '(' || c == '{' || c == '[' then depth := depth + 1
    else if (c == ')' || c == '}' || c == ']') && depth > 0 then depth := depth - 1
    else if c == ':' && depth == 0 && topColonIdx.isNone then
      topColonIdx := some i
  let rhs := match topColonIdx with
    | some idx => trimStr (String.ofList ((chars.extract (idx + 1) chars.size).toList))
    | none => trimStr inner
  return (rhs.splitOn " ").headD ""

/-- Find the first bracketed typeclass binder `[Class ...]` inside `line` matching one of
    `variants`, returning `(startCharIdx, endCharIdxExclusive)` (including one leading space
    when present inline). -/
private def findBracketBinder (line : String) (variants : Array String) : Option (Nat × Nat × String) := Id.run do
  let chars := line.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  while i < n do
    if chars[i]! == '[' then
      let mut j := i + 1
      let mut depth : Nat := 1
      while j < n && depth > 0 do
        if chars[j]! == '[' then depth := depth + 1
        else if chars[j]! == ']' then depth := depth - 1
        j := j + 1
      if depth == 0 then
        let inner := trimStr (String.ofList ((chars.extract (i + 1) (j - 1)).toList))
        let headCandidate := extractBracketClassHead inner
        if variants.contains headCandidate then
          let removed := String.ofList ((chars.extract i j).toList)
          let startIdx := if i > 0 && chars[i - 1]! == ' ' then i - 1 else i
          return some (startIdx, j, removed)
    i := i + 1
  return none

/-- Remove one unused `[Class ...]` binder from a theorem declaration in `filePath`.
    Uses Lean's exact kernel `DeclarationRange` (`startLineOpt` / `endLineOpt`) when available,
    falling back to header search by theorem short name. -/
private def removeTypeclassFromFile (filePath : System.FilePath) (thmFullName : String)
    (classFullName : String) (startLineOpt endLineOpt : Option Nat)
    : IO (Bool × Option Nat × Option String) := do
  let content ← IO.FS.readFile filePath
  let hasTrailingNl := content.endsWith "\n"
  let mut lines := (content.splitOn "\n").toArray
  if hasTrailingNl && !lines.isEmpty && lines.back!.isEmpty then
    lines := lines.pop
  let variants := classVariants classFullName

  let (searchStart, searchEnd) : Nat × Nat :=
    match startLineOpt with
    | some sl =>
      let s0 := if sl > 0 then sl - 1 else 0
      let e0 := match endLineOpt with
        | some el => min lines.size (max (s0 + 12) el)
        | none => min lines.size (s0 + 12)
      (s0, e0)
    | none =>
      let shortThm := (thmFullName.splitOn ".").getLastD thmFullName
      let foundIdx := Id.run do
        for idx in [:lines.size] do
          let l := lines[idx]!
          if (hasSubstr l s!"theorem {shortThm}" || hasSubstr l s!"lemma {shortThm}") then
            return some idx
        return none
      match foundIdx with
      | some idx => (idx, min lines.size (idx + 12))
      | none => (0, 0)

  for j in [searchStart:searchEnd] do
    let line := lines[j]!
    match findBracketBinder line variants with
    | some (st, en, removedTxt) =>
      let trimmed := trimStr line
      if trimmed == removedTxt then
        -- Standalone indented binder line: delete entire line
        let mut newLines : Array String := #[]
        for k in [:lines.size] do
          if k != j then newLines := newLines.push lines[k]!
        let out := String.intercalate "\n" newLines.toList ++ (if hasTrailingNl then "\n" else "")
        IO.FS.writeFile filePath out
        return (true, some (j + 1), some removedTxt)
      else
        let chars := line.toList.toArray
        let left := String.ofList ((chars.extract 0 st).toList)
        let right := String.ofList ((chars.extract en chars.size).toList)
        let newLine := left ++ right
        let newLines := lines.set! j newLine
        let out := String.intercalate "\n" newLines.toList ++ (if hasTrailingNl then "\n" else "")
        IO.FS.writeFile filePath out
        return (true, some (j + 1), some removedTxt)
    | none =>
      if hasSubstr line ":=" then
        break
  return (false, none, none)

private def rebuildModules (projectDir : System.FilePath) (modules : Array String)
    (useLake : Bool) (leanPath : Option String) : IO (Bool × String) := do
  let envPairs : Array (String × Option String) :=
    match leanPath with
    | some lp => #[("LEAN_PATH", some lp)]
    | none => #[]
  if useLake then
    let out ← IO.Process.output {
      cmd := "lake"
      args := #["build"] ++ modules
      cwd := some projectDir
      env := envPairs
    }
    return (out.exitCode == 0, trimStr (out.stderr ++ out.stdout))
  else
    for mod in modules do
      match ← resolveModuleFile projectDir mod with
      | none => return (false, s!"Module file not found for {mod}")
      | some f =>
        let olean := f.withExtension "olean"
        let out ← IO.Process.output {
          cmd := "lean"
          args := #["-o", olean.toString, f.toString]
          cwd := some projectDir
          env := envPairs
        }
        if out.exitCode != 0 then
          return (false, trimStr (out.stderr ++ out.stdout))
    return (true, "")

structure WeakenCandidate where
  module : String
  thmName : String
  className : String
  startLine : Option Nat
  endLine : Option Nat
  deriving ToJson, FromJson

structure WeakenWaveScan where
  skippedInstances : Nat
  candidates : Array WeakenCandidate
  transitiveCandidates : Array (String × String × String × Array String)
  deriving ToJson, FromJson

/-- Extract class name from either `[ClassName]` (anonymous instance) or `instName:ClassName` (named instance). -/
private def extractCandidateClass (item : String) : Option String :=
  if item.startsWith "[" && item.endsWith "]" then
    some (dropRightStr (dropStr item 1) 1)
  else
    match item.splitOn ":" with
    | [_, cls] => if cls.isEmpty then none else some cls
    | _ => none

/-- Single-wave kernel scan (runs inside a fresh subprocess via `--internal-weaken-scan`
    so updated `.olean` files after `lake build` are always loaded cleanly). -/
unsafe def scanWaveIO (projectDir : System.FilePath) (modules : Array String)
    (noLake : Bool) (leanPath : Option String) : IO WeakenWaveScan := do
  Kernel.initTargetSearchPath (some projectDir) leanPath noLake
  let extracted ← Kernel.extractModules modules (runSemantic := false)
  let audit := Graph.analyze extracted { label := "weaken-scan", runSemantic := false }
  let thmByName : Std.HashMap String TheoremAudit :=
    extracted.theorems.foldl (fun m r => m.insert r.name r) {}

  let mut cands : Array WeakenCandidate := #[]
  for hit in audit.unusedImplicitProp do
    let (sl, el) := match thmByName[hit.theoremName]? with
      | some r => (r.declStartLine, r.declEndLine)
      | none => (none, none)
    for item in hit.unused do
      if let some cls := extractCandidateClass item then
        cands := cands.push {
          module := hit.module
          thmName := hit.theoremName
          className := cls
          startLine := sl
          endLine := el
        }

  let mut transCands : Array (String × String × String × Array String) := #[]
  for hit in audit.transitiveUnusedImplicitProp do
    for e in hit.entries do
      if let some cls := extractCandidateClass e.binder then
        transCands := transCands.push (hit.module, hit.theoremName, cls, e.via)

  return {
    skippedInstances := audit.unusedInstanceProp.size
    candidates := cands
    transitiveCandidates := transCands
  }

private def runWaveScanSubprocess (selfBin : System.FilePath) (projectDir : System.FilePath)
    (modules : Array String) (noLake : Bool) (leanPath : Option String) : IO WeakenWaveScan := do
  let mut args : Array String := #["--internal-weaken-scan", "--project", projectDir.toString]
  if noLake then args := args.push "--no-lake"
  if let some lp := leanPath then
    args := args.push "--lean-path"
    args := args.push lp
  args := args ++ modules
  let out ← IO.Process.output { cmd := selfBin.toString, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"Wave kernel scan failed (exit {out.exitCode}): {trimStr out.stderr}"
  match Json.parse (trimStr out.stdout) with
  | .error e => throw <| IO.userError s!"Failed to parse wave scan JSON: {e}"
  | .ok j =>
    match fromJson? (α := WeakenWaveScan) j with
    | .error e => throw <| IO.userError s!"Invalid wave scan payload: {e}"
    | .ok scan => pure scan

/-- Iterative fixpoint auto-weakener: removes unused `Prop`-typed typeclass binders
    across Lean 4 source files in waves until fixpoint, using Lean's exact
    `DeclarationRanges` and rolling back automatically if a wave fails to rebuild. -/
def runWeaken (projectDir : System.FilePath) (modules : Array String)
    (apply : Bool := false) (maxWaves : Nat := 10)
    (noLake : Bool := false) (leanPath : Option String := none) : IO UInt32 := do
  let hasLake := (← (projectDir / "lakefile.toml").pathExists) || (← (projectDir / "lakefile.lean").pathExists)
  let useLake := !noLake && hasLake
  let selfBin ← IO.appPath

  let mut totalRemoved : Nat := 0
  let mut completedWaves : Nat := 0
  let mut touchedFiles : Std.HashSet String := {}

  for wave in [1 : maxWaves + 1] do
    let scan ← runWaveScanSubprocess selfBin projectDir modules noLake leanPath
    if wave == 1 && scan.skippedInstances > 0 then
      IO.println s!"[weaken] Skipped {scan.skippedInstances} `instance` declaration(s) with unused Prop typeclasses (potential typeclass search guards)."
    if scan.candidates.isEmpty then
      IO.println s!"[weaken] Wave {wave}: 0 unused Prop typeclass binders remaining (fixed point reached)."
      break

    if !apply then
      IO.println s!"[weaken --dry-run] Found {scan.candidates.size} wave-1 removable Prop typeclass binder(s):"
      for c in scan.candidates do
        let loc := match ← resolveModuleFile projectDir c.module with
          | some f =>
            let lineTag := match c.startLine with | some l => s!":{l}" | none => ""
            s!"{f}{lineTag}"
          | none => c.module
        IO.println s!"  - {loc} :: {c.thmName}  remove [{c.className}]"
      if !scan.transitiveCandidates.isEmpty then
        let total := scan.candidates.size + scan.transitiveCandidates.size
        IO.println s!"[weaken --dry-run] Plus {scan.transitiveCandidates.size} predicted transitive cascade candidate(s) (total {total}):"
        for (mod, tname, cls, via) in scan.transitiveCandidates do
          IO.println s!"  ~ (cascade) {mod} :: {tname}  remove [{cls}]  via {via.toList}"
      return 0

    let mut backups : Std.HashMap String String := {}
    let mut waveEdits : Array (String × Nat × String × String) := #[]
    for c in scan.candidates do
      match ← resolveModuleFile projectDir c.module with
      | none => continue
      | some f =>
        let fKey := f.toString
        if !backups.contains fKey then
          backups := backups.insert fKey (← IO.FS.readFile f)
        let (ok, lineOpt, removedOpt) ← removeTypeclassFromFile f c.thmName c.className c.startLine c.endLine
        if ok then
          waveEdits := waveEdits.push (fKey, lineOpt.getD 0, c.thmName, removedOpt.getD s!"[{c.className}]")

    if waveEdits.isEmpty then
      IO.println s!"[weaken] Wave {wave}: {scan.candidates.size} candidate(s) found, none matched editable source signatures; stopping."
      break

    IO.println s!"[weaken] Wave {wave}: removing {waveEdits.size} unused typeclass binder(s) and rebuilding..."
    let (buildOk, buildLog) ← rebuildModules projectDir modules useLake leanPath
    if !buildOk then
      IO.println s!"[weaken] Wave {wave} rebuild FAILED; rolling back {backups.size} file(s)."
      for (fKey, orig) in backups.toList do
        IO.FS.writeFile fKey orig
      if !buildLog.isEmpty then
        IO.println buildLog
      return 1

    for (fKey, lineNo, tname, removedTxt) in waveEdits do
      touchedFiles := touchedFiles.insert fKey
      IO.println s!"    - {fKey}:{lineNo} ({tname}): removed {removedTxt}"
    totalRemoved := totalRemoved + waveEdits.size
    completedWaves := completedWaves + 1

  IO.println s!"\n[weaken] Done: {totalRemoved} theorem(s) weakened across {touchedFiles.size} file(s) in {completedWaves} wave(s)."
  return 0

end LeanCut.Weaken
