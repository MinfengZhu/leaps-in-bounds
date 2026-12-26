/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Ullrich
-/
/- Kernel replay from Lean 4.36's LeanChecker. Statement and axiom checks
   from Leaps in Bounds scripts/check_lean.lean. Run check31.py from formal/. -/
import Lean
open Lean

unsafe def replayFromImports (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  -- Load all module data parts (exported, server, private)
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  -- Collect constants from last ("most private") part, which subsumes all prior ones
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  env.freeRegions

/-- Axioms a proof may depend on. Notably excludes `sorryAx` and
`Lean.ofReduceBool` (used by `native_decide`, which trusts the compiler). -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Cert where
  id : String
  statementModule : Name
  statement : Name
  args : List Expr
  proofModule : Name
  thm : Name

def check (env : Environment) (c : Cert) : IO (Option String) := do
  -- The statement must be the trusted one, not a declaration of the same name
  -- elsewhere. (Importing two declarations with the same name fails.)
  unless (env.getModuleIdxFor? c.statement).isSome &&
      env.getModuleIdxFor? c.statement == env.getModuleIdx? c.statementModule do
    return s!"{c.statement} is not declared in {c.statementModule}"
  let some info := env.find? c.thm
    | return s!"Unknown theorem {c.thm}"
  unless env.getModuleIdxFor? c.thm == env.getModuleIdx? c.proofModule do
    return s!"{c.thm} is not declared in {c.proofModule}"
  let .thmInfo val := info
    | return s!"{c.thm} is not a theorem"
  unless val.levelParams.isEmpty do
    return s!"{c.thm} has universe parameters"
  let expected := mkAppN (mkConst c.statement) c.args.toArray
  unless val.type == expected || Kernel.isDefEqGuarded env {} val.type expected do
    return s!"{c.thm} has type `{val.type}`, not `{expected}`"
  return none

/-- The constants that the declaration `c` refers to directly. -/
def directDeps (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some (.quotInfo _) | none => #[]

/-- The disallowed axioms that each of `thms` depends on, for those that
depend on any. Walks the declarations directly rather than using
`collectAxioms`, which reads axiom lists stored in compiled modules, and those
come from the submission. All the theorems share one walk, which records who
uses each constant, so the theorems that reach a disallowed axiom can be found
by walking back from it. -/
def disallowedAxioms (env : Environment) (thms : List Name) : NameMap (List Name) := Id.run do
  let mut seen : NameSet := thms.foldl (·.insert ·) {}
  let mut stack := thms
  let mut users : NameMap (Array Name) := {}
  let mut disallowed : List Name := []
  while true do
    let c :: rest := stack | break
    stack := rest
    if let some (.axiomInfo _) := env.find? c then
      unless c ∈ allowedAxioms do disallowed := c :: disallowed
    for d in directDeps env c do
      users := users.insert d ((users.getD d #[]).push c)
      unless seen.contains d do
        seen := seen.insert d
        stack := d :: stack
  let thmSet : NameSet := thms.foldl (·.insert ·) {}
  let mut result : NameMap (List Name) := {}
  for ax in disallowed do
    let mut reached : NameSet := NameSet.empty.insert ax
    let mut queue := [ax]
    while true do
      let c :: rest := queue | break
      queue := rest
      if thmSet.contains c then
        result := result.insert c (ax :: result.getD c [])
      for u in users.getD c #[] do
        unless reached.contains u do
          reached := reached.insert u
          queue := u :: queue
  return result

/-- Modules whose compiled files come from the submission rather than from the
trusted build. -/
def isProofModule (module : Name) : Bool :=
  (`LeapsInBounds.Proofs).isPrefixOf module


unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then
    let c : Cert := {
      id := "three-color-ramsey-3-3-4-upper-31"
      statementModule := `LeapsInBounds.Statements.ThreeColorRamsey
      statement := `LeapsInBounds.ThreeColorRamsey.UpperBound
      args := ([3,3,4,31] : List Nat).map mkNatLit
      proofModule := `LeapsInBounds.Proofs.ThreeColorUpper31
      thm := `LeapsInBounds.Proofs.ThreeColorRamseyRecurrence.upper31 }
    let env ← importModules #[{module := c.statementModule}, {module := c.proofModule}] {}
    if let some e ← check env c then throw <| IO.userError e
    if let some ax := (disallowedAxioms env [c.thm]).get? c.thm then
      throw <| IO.userError s!"unexpected axioms: {ax}"
    for m in env.header.moduleNames do
      if isProofModule m then IO.println m
  else
    for m in args do replayFromImports m.toName
