import Heddon

/-! Print the two theorem statements, and fail if an additional axiom occurs. -/
open Lean
#check Square.heddon_7_1
#check Square.heddon_equality
#print axioms Square.heddon_7_1
#print axioms Square.heddon_equality
run_cmd do
  for thm in #[``Square.heddon_7_1, ``Square.heddon_equality] do
    let deps ← collectAxioms thm
    for ax in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} used by {thm}"
