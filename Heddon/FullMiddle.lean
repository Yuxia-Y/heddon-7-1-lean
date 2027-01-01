import Heddon.Faces
import Heddon.Checked
import Heddon.Sound
open Real Finset
noncomputable section
namespace Square
lemma range2 {y : Row} (fe : Feasible y) (i : Fin 6) : y i ≤ 2 := by
  obtain ⟨a,h0,h1,h2,h3⟩ := fe
  have A := (a 0 (by decide)).2
  have B := (a 1 (by decide)).2
  have C := (a 2 (by decide)).2
  by_cases h : i.val < 4
  · linarith [(a i h).2]
  have e : i=4 ∨ i=5 := by omega
  rcases e with rfl|rfl <;> linarith [h0.2,h1.2]
namespace Box
lemma lvP (k : Layer) : Has (lv (num k)) (price k) := level_price k ▸ lvH (num k)
lemma no_star {y : Row} (h : Candidate 2 y) (hy : y ≠ star) :
    H 5.15 (price .two) (ref 4.47 5.34) y < 3.64 := by
  have hu := range2 (cand_ok h).1
  rcases h with ⟨i,e,rfl⟩ | ⟨i,j,a,b,rfl⟩
  · exact False.elim (hy ((congrArg pt (key2 i e)).trans star_eq))
  have r : testH (lv 2) (crossB i j 2) 5150 4470 5340 3640 = true := fromX nc a b
  apply evalH (lvP .two) (interp a b) hu r <;> norm_num
lemma star_t : H 5.15 (price .two) (ref 4.75 4.94) star < 3.378 := by
  rw [← star_eq]
  have r : testH (lv 2) (ptB 5) 5150 4750 4940 3378 = true := sc
  apply evalH (lvP .two) (vtx 5) (range2 (feasibleV 5)) r <;> norm_num
lemma certified (k : Layer) {y : Row} (h : Candidate (num k) y) : Certified k y := by
  obtain ⟨r,hy,ht⟩ := fromC (cv k) (cx k) h
  obtain ⟨fe,he⟩ := cand_ok h
  rw [level_price] at he
  have rg (i) := bounds_of_faces fe i
  simp only [he] at rg
  have hu := range2 fe
  have hc := lvP k
  unfold base at ht
  rw [Bool.and_eq_true] at ht
  refine ⟨he,rg,mom_ok hc hy ht.1,?_,?_,?_,?_,?_,?_⟩
  · cases k <;> simp only [Bool.and_eq_true] at ht <;> unfold atOne
    · apply evalH hc hy hu ht.2.1.1.1 <;> norm_num
    · apply evalH hc hy hu ht.2.1.1 <;> norm_num
    · apply evalH hc hy hu ht.2.1.1 <;> norm_num
  · cases k <;> simp only [Bool.and_eq_true] at ht <;> unfold atHalf
    · apply evalH hc hy hu ht.2.1.1.2 <;> norm_num
    · apply evalH hc hy hu ht.2.1.2 <;> norm_num
    · apply evalH hc hy hu ht.2.1.2 <;> norm_num
  · cases k <;> simp only [Bool.and_eq_true] at ht <;> simp only [atEnd]
    · apply evalH hc hy hu ht.2.1.2 <;> norm_num
    · apply evalH hc hy hu ht.2.2 <;> norm_num
    · apply evalH hc hy hu ht.2.2 <;> norm_num
  · rintro rfl; exact no_star h
  · rintro rfl rfl; exact star_t
  · rintro rfl
    simp only [Bool.and_eq_true] at ht
    apply evalH hc hy hu ht.2.2 <;> norm_num
end Box
def best (m : ℕ) (x : ℝ) := max (M (αm m) x) (S (αm m) (βm m) x)
theorem middle_complete {m : ℕ} [NeZero m] (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x)
    (k : Layer) {Y : Rows m} (hc : ∀ j, Candidate (num k) (row Y j)) :
    N Y (level (num k)) x < best m x := by
  rw [level_price]
  exact exclude_middle hm (fun j => Box.certified k (hc j)) hx
end Square
