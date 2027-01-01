import Heddon.Menu
namespace Square.Box
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
theorem c2 : checkX 2 (base .two) = true := by decide +kernel
theorem c3 : checkX 3 (base .three) = true := by decide +kernel
theorem c4 : checkX 4 (base .four) = true := by decide +kernel
theorem cv (k : Layer) : checkV (num k) (base k) = true := by cases k <;> decide +kernel
theorem cx (k : Layer) : checkX (num k) (base k) = true := by
  cases k; exact c2; exact c3; exact c4
theorem nc : checkX 2 noStarB = true := by decide +kernel
theorem sc : starB = true := by decide +kernel
theorem si : checkX 1 sideB = true := by decide +kernel
theorem mc : (List.finRange 15).all (fun i => if key i < 5 ∧ i ≠ 5 then
    matchB (crossB i 14 5) else true) = true := by decide +kernel
end Square.Box
