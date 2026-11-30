import LeanCut.Types

namespace LeanCut.Manifest

private def stripComment (line : String) : String := Id.run do
  let mut inStr := false
  let mut escaped := false
  let mut out : Array Char := #[]
  for c in line.toList do
    if inStr then
      out := out.push c
      if escaped then
        escaped := false
      else if c == '\\' then
        escaped := true
      else if c == '"' then
        inStr := false
    else
      if c == '"' then
        inStr := true
        out := out.push c
      else if c == '#' then
        break
      else
        out := out.push c
  return String.ofList out.toList

private def unquote (raw : String) : Except String String := do
  let s := trimStr raw
  if s.startsWith "\"" && s.endsWith "\"" && s.length >= 2 then
    let inner := dropRightStr (dropStr s 1) 1
    let mut out : Array Char := #[]
    let mut esc := false
    for c in inner.toList do
      if esc then
        match c with
        | 'n' => out := out.push '\n'
        | 't' => out := out.push '\t'
        | '"' => out := out.push '"'
        | '\\' => out := out.push '\\'
        | other => out := out.push other
        esc := false
      else if c == '\\' then
        esc := true
      else
        out := out.push c
    return String.ofList out.toList
  else
    throw s!"expected quoted string, got: {raw}"

private def parseStringArray (raw : String) : Except String (Array String) := do
  let s := trimStr raw
  if !s.startsWith "[" || !s.endsWith "]" then
    throw s!"expected string array `[...]`, got: {raw}"
  let inner := trimStr (dropRightStr (dropStr s 1) 1)
  if inner.isEmpty then return #[]
  let mut items : Array String := #[]
  let mut cur : Array Char := #[]
  let mut inStr := false
  let mut esc := false
  for c in inner.toList do
    if inStr then
      cur := cur.push c
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == '"' then inStr := false
    else
      if c == '"' then
        inStr := true
        cur := cur.push c
      else if c == ',' then
        let tok := trimStr (String.ofList cur.toList)
        if !tok.isEmpty then
          items := items.push (← unquote tok)
        cur := #[]
      else
        cur := cur.push c
  let lastTok := trimStr (String.ofList cur.toList)
  if !lastTok.isEmpty then
    items := items.push (← unquote lastTok)
  return items

private def parseBoolVal (raw : String) : Except String Bool :=
  match trimStr raw with
  | "true" => pure true
  | "false" => pure false
  | other => throw s!"expected `true` or `false`, got: {other}"

private def splitKeyVal (line : String) : Option (String × String) := Id.run do
  let chars := line.toList
  let mut idx := 0
  for c in chars do
    if c == '=' then
      let k := trimStr (String.ofList (chars.take idx))
      let v := trimStr (String.ofList (chars.drop (idx + 1)))
      return some (k, v)
    idx := idx + 1
  return none

private def hasBalancedBrackets (s : String) : Bool := Id.run do
  let mut depth : Int := 0
  let mut inStr := false
  let mut esc := false
  for c in s.toList do
    if inStr then
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == '"' then inStr := false
    else
      if c == '"' then inStr := true
      else if c == '[' then depth := depth + 1
      else if c == ']' then depth := depth - 1
  return depth <= 0

/-- Parse a `lean-cut.toml` seam manifest. Supports flat keys or `[seam]` / `[policy]` sections
    and single-line or multi-line string arrays. -/
def parseToml (content : String) : Except String SeamManifest := do
  let rawLines := content.splitOn "\n"
  let mut logical : Array String := #[]
  let mut pending : Option String := none
  for rawLine in rawLines do
    let clean := trimStr (stripComment rawLine)
    if clean.isEmpty then continue
    match pending with
    | some acc =>
      let joined := acc ++ " " ++ clean
      if hasBalancedBrackets joined then
        logical := logical.push joined
        pending := none
      else
        pending := some joined
    | none =>
      if clean.startsWith "[" && clean.endsWith "]" then
        -- Section header like `[seam]` or `[policy]` — accepted and ignored (flat namespace)
        continue
      else if hasSubstr clean "=" && !hasBalancedBrackets clean then
        pending := some clean
      else
        logical := logical.push clean
  if let some unclosed := pending then
    throw s!"unclosed array in lean-cut.toml near: {unclosed}"

  let mut m : SeamManifest := {}
  for entry in logical do
    let some (k, v) := splitKeyVal entry
      | throw s!"malformed line in lean-cut.toml: {entry}"
    match k with
    | "label" => m := { m with label := some (← unquote v) }
    | "modules" => m := { m with modules := ← parseStringArray v }
    | "entries" => m := { m with entries := ← parseStringArray v }
    | "claims" => m := { m with claims := ← parseStringArray v }
    | "refusals" => m := { m with refusals := ← parseStringArray v }
    | "allowed_premises" => m := { m with allowedPremises := ← parseStringArray v }
    | "allowed_escapes" => m := { m with allowedEscapes := ← parseStringArray v }
    | "allowed_axioms" => m := { m with allowedAxioms := ← parseStringArray v }
    | "allow_bv_decide" => m := { m with allowBvDecide := ← parseBoolVal v }
    | "allow_native_decide" => m := { m with allowNativeDecide := ← parseBoolVal v }
    | "strict_boundary" => m := { m with strictBoundary := ← parseBoolVal v }
    | other => throw s!"unknown key `{other}` in lean-cut.toml"
  return m

def loadFile (path : System.FilePath) : IO SeamManifest := do
  let content ← IO.FS.readFile path
  match parseToml content with
  | .ok m => pure m
  | .error err => throw <| IO.userError s!"{path}: {err}"

end LeanCut.Manifest
