/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Lean

/-!
Which definitions of a library do its tests use? Run in the folder of the library, after
`lake build` and `lake test`:

    lake env lean --run coverage.lean <Library>

A definition is *reached* if a file in `<Library>Test` names it, or names something whose statement or
whose body contains it, and so on. A theorem passes on what its statement contains, not what its
proof uses. What the tests name is read from the reference data (`.ilean`) that Lean writes for the
editor, so `h.foo` and `.foo` count, and comments do not.

Instances, constructors, fields and what Lean generates are not listed. The program fails if a
definition is not reached, unless `<Library>Test/untested.txt` names it, one in a line, with
the reason behind a space.
-/

open Lean

/-- The declarations that the file with this reference data names. -/
def namedIn (file : System.FilePath) : IO (Array Name) := do
  let mut names := #[]
  for (ident, _) in (← Server.Ilean.load file).references.toList do
    if let .const _ n := ident then names := names.push n.toName
  return names

/-- What a declaration passes on: its statement and, unless it is a theorem, its body. -/
def passesOn (env : Environment) (n : Name) : Array Name := Id.run do
  let some info := env.find? n | return #[]
  let mut out := info.type.getUsedConstants
  match info with
  | .defnInfo d => out := out ++ d.value.getUsedConstants
  | .opaqueInfo d => out := out ++ d.value.getUsedConstants
  | .inductInfo d => out := out ++ d.ctors.toArray
  | .ctorInfo d => out := out.push d.induct
  | .recInfo d => out := out ++ d.all.toArray
  | _ => pure ()
  return out

/-- Is `n` a definition that somebody wrote? -/
def isWritten (env : Environment) (n : Name) : Bool :=
  let kind := match env.find? n with
    | some (.defnInfo _) | some (.opaqueInfo _) | some (.inductInfo _) => true
    | _ => false
  kind && !n.isInternalDetail && !isPrivateName n && (declRangeExt.find? env n).isSome
    && !env.isProjectionFn n && !Meta.isInstanceCore env n && !isAuxRecursor env n
    && !isNoConfusion env n && !isReservedName env n

unsafe def main (args : List String) : IO UInt32 := do
  let [lib] := args | throw <| IO.userError "usage: coverage.lean <Library>"
  let test := lib ++ "Test"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let dir : System.FilePath := ".lake" / "build" / "lib" / "lean"
  let files := (← (dir / test).walkDir).filter (·.extension == some "ilean")
  if files.isEmpty then throw <| IO.userError s!"no compiled tests in {dir / test}; run `lake test`"
  let mut queue := #[]
  for f in files do queue := queue ++ (← namedIn f)
  let env ← importModules #[{ module := lib.toName, importAll := true }] {} (loadExts := true)
  let ours (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!.getRoot == lib.toName
    | none => false
  let mut reached : NameSet := {}
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if reached.contains n || !ours n then continue
    reached := reached.insert n
    queue := queue ++ passesOn env n
  let mut definitions := #[]
  let mut theorems := 0
  let mut theoremsReached := 0
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless m.getRoot == lib.toName do continue
    for n in data.constNames do
      if isWritten env n then definitions := definitions.push n
      else if (env.find? n matches some (.thmInfo _)) && !n.isInternalDetail
          && !isPrivateName n && (declRangeExt.find? env n).isSome then
        theorems := theorems + 1
        if reached.contains n then theoremsReached := theoremsReached + 1
  if definitions.isEmpty then throw <| IO.userError s!"no definition of {lib} was found"
  let listed : System.FilePath := test / "untested.txt"
  let mut excused : NameSet := {}
  if ← listed.pathExists then
    for line in ← IO.FS.lines listed do
      match (line.trimAscii.toString.splitOn " ").filter (· != "") with
      | [] => pure ()
      | [n] => throw <| IO.userError s!"{listed}: {n} has no reason"
      | n :: _ => excused := excused.insert n.toName
  let missing := definitions.filter (!reached.contains ·)
  IO.println s!"{lib}: the tests reach {definitions.size - missing.size} of {definitions.size} \
    definitions and name {theoremsReached} of {theorems} theorems"
  let mut bad := false
  for n in missing do
    unless excused.contains n do
      bad := true
      IO.println s!"  no test: {n}"
  for n in excused.toList do
    unless missing.contains n do
      bad := true
      IO.println s!"  {listed} names {n}, which is reached or does not exist"
  return if bad then 1 else 0
