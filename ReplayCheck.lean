import Lean
import Lean.Replay

/-! A second pass using Lean's kernel on the compiled declarations. This file does
not import Heddon. For each unit this script loads its direct imports,
then kernel-checks its declarations. This avoids merging private compiler names. -/
open Lean

def project : Array Name := #[
  `Heddon.Base, `Heddon.Boxes, `Heddon.Menu, `Heddon.Checked, `Heddon.Faces, `Heddon.Sound,
  `Heddon.FullMiddle, `Heddon.Hull, `Heddon.Penalty, `Heddon.Select, `Heddon.Ends,
  `Heddon.Matches, `Heddon.Family, `Heddon.Optimal, `Heddon.Reduce, `Heddon.Witness,
  `Heddon.Layers, `Heddon.GlobalResult, `Heddon]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut total := 0
  let selected := project.filter (fun m => args == [m.toString])
  if selected.isEmpty then
    throw (IO.userError "provide exactly one project module as argument (see replay.py)")
  for mod in selected do
    let (md, _) ← readModuleData (← findOLean mod)
    let env ← importModules md.imports {} 0
    let mut table : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        -- Lean also emits a runtime implementation of this structural recursion.
        -- No proof may depend on an unsafe declaration in the kernel.
        if ci.name == `Replay.bits._unsafe_rec then
          IO.println s!"runtime-only auxiliary excluded: {ci.name}"
          continue
        throw (IO.userError s!"unsafe or partial project constant {ci.name}")
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"new project axiom {ci.name}")
      table := table.insert ci.name ci
    let checked ← env.replay table
    total := total + table.size
    IO.println s!"{mod}   {table.size} declarations replayed"
    (← IO.getStdout).flush
    if mod == `Heddon then
      for n in #[`Square.heddon_7_1, `Square.heddon_equality] do
        match checked.find? n with
        | some (.thmInfo _) => IO.println s!"checked theorem {n}"
        | _ => throw (IO.userError s!"missing theorem {n}")
  IO.println s!"PASS   {total} declarations"
