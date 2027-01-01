import Heddon

/-!
Optional addendum. Reduce the algebraic non-tie observation to an explicit
Gelfond–Schneider input. This file is not imported by the main proof.
-/
open Real
noncomputable section
namespace Square
def factor (m q : ℕ) (d : ℝ) := 1+coeff m q*((d-1)^2/d)
def sideIndex (m : ℕ) := if m%4=2 then m/2-1 else m/2
lemma factor_pos {m q : ℕ} {d : ℝ} (hd : 1 < d) (h : 0 < coeff m q) :
    1 < factor m q d := by
  unfold factor
  have a := sub_pos.mpr hd
  have b : 0 < d := by linarith
  exact lt_add_of_pos_right _ (mul_pos h (div_pos (sq_pos_of_pos a) b))
/-- The positive base in the power identity is not 1. -/
theorem tie_reduction (m : ℕ) (d : ℝ) (hm : 3 ≤ m) (hd : 1 < d)
    (tie : PhiMatch d m = PhiSide d m) :
    let A := factor m (m/2) d
    let B := factor m (sideIndex m) d
    let P := factor m (m/2) (d^2)
    0 < P^2 * B / A ∧ P^2 * B / A ≠ 1 ∧ (P^2 * B / A)^t = A*B := by
  let A := factor m (m/2) d
  let B := factor m (sideIndex m) d
  let P := factor m (m/2) (d^2)
  have u : 0 < coeff m (m/2) := by change 0 < αm m; linarith [(counts hm).lower]
  have v : 0 < coeff m (sideIndex m) := by change 0 < βm m; linarith [(counts hm).sideLower]
  have ah : 1 < A := factor_pos hd u
  have bh : 1 < B := factor_pos hd v
  have ph : 1 < P := factor_pos (by nlinarith : 1 < d^2) u
  have ap : 0 < A := by linarith
  have bp : 0 < B := by linarith
  have pp : 0 < P := by linarith
  have r : PhiSide d m = s * log B + (1-s)*log A := by
    unfold PhiSide A B sideIndex
    split <;> simp only [Jm,factor,coeff]; ring
  rw [r] at tie
  change t*log P = s * log B+(1-s)*log A at tie
  have pos : 0 < P^2*B/A := by positivity
  have e : (P^2*B/A)^t = A*B := by
    rw [rpow_def_of_pos pos,log_div (by positivity) ap.ne',log_mul (by positivity) bp.ne',log_pow]
    rw [← exp_log (mul_pos ap bp),log_mul ap.ne' bp.ne']
    congr 1
    unfold s at tie
    norm_num
    linarith
  refine ⟨pos,?_,e⟩
  change P^2*B/A ≠ 1
  intro h
  rw [h,one_rpow] at e
  nlinarith
end Square
end
#print axioms Square.tie_reduction
