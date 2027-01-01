import Heddon.Faces
open Real Finset
noncomputable section
namespace Square
def lin (f u : Row) := ∑ i, f i * u i
lemma lin6 (f u : Row) : lin f u = f 0*u 0+f 1*u 1+f 2*u 2+f 3*u 3+f 4*u 4+f 5*u 5 := by
  simp [lin,Fin.sum_univ_succ];ring
lemma linmix (f : Row) (a b : ℝ) (u v : Row) :
    lin f (fun i => a*u i+b*v i) = a*lin f u+b*lin f v := by
  rw [lin6,lin6,lin6];ring
private lemma add_abs_le {x y c : ℝ} (h : |x+y| ≤ c) (g : |x-y| ≤ c) :
    |x|+|y| ≤ c := by
  rw [abs_le] at h g
  rcases le_total x 0 with a|a <;> rcases le_total y 0 with b|b
  · rw [abs_of_nonpos a,abs_of_nonpos b]; linarith
  · rw [abs_of_nonpos a,abs_of_nonneg b]; linarith
  · rw [abs_of_nonneg a,abs_of_nonpos b]; linarith
  rw [abs_of_nonneg a,abs_of_nonneg b]; linarith
private lemma rem {a b p q d u z : ℝ} (lp : 0 ≤ p) (hp : p ≤ 2*d)
    (lq : 0 ≤ q) (hq : q ≤ 2*d) (h0 : u ≤ z) (h1 : u+2*a ≤ z)
    (h2 : u+2*b ≤ z) (h3 : u+2*a+2*b ≤ z) :
    d*u+p*a+q*b ≤ d*z := by
  have hd : 0 ≤ d := by linarith
  rcases le_total a 0 with A|A <;> rcases le_total b 0 with B|B
  · linarith [mul_le_mul_of_nonneg_left h0 hd,mul_nonpos_of_nonneg_of_nonpos lp A,
      mul_nonpos_of_nonneg_of_nonpos lq B]
  · linarith [mul_le_mul_of_nonneg_left h2 hd,mul_nonpos_of_nonneg_of_nonpos lp A,
      mul_le_mul_of_nonneg_right hq B]
  · linarith [mul_le_mul_of_nonneg_left h1 hd,mul_nonpos_of_nonneg_of_nonpos lq B,
      mul_le_mul_of_nonneg_right hp A]
  · linarith [mul_le_mul_of_nonneg_left h3 hd,mul_le_mul_of_nonneg_right hp A,
      mul_le_mul_of_nonneg_right hq B]
private lemma combine {a b c d A B C L U z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hA : A ≤ z) (hB : B ≤ z) (hC : C ≤ z) (hL : L ≤ d*z) (hz : 0 ≤ z)
    (eq : U = a*A+b*B+c*C+L)
    (extra : a+b+c+d ≤ 1 ∨ (A+B+C ≤ 2*z ∧ a+b+d ≤ 1 ∧ b+c+d ≤ 1 ∧ a+c+d ≤ 1)) :
    U ≤ z := by
  by_cases g : a+b+c+d ≤ 1
  · linarith [mul_le_mul_of_nonneg_left hA ha,mul_le_mul_of_nonneg_left hB hb,
      mul_le_mul_of_nonneg_left hC hc,mul_le_mul_of_nonneg_right g hz]
  obtain ⟨h,h1,h2,h3⟩ := extra.resolve_left g
  let r := a+b+c+d-1
  linarith only [hL,eq,mul_le_mul_of_nonneg_left h (show 0 ≤ r by unfold r; linarith),
    mul_le_mul_of_nonneg_left hA (show 0 ≤ a-r by unfold r;linarith),
    mul_le_mul_of_nonneg_left hB (show 0 ≤ b-r by unfold r;linarith),
    mul_le_mul_of_nonneg_left hC (show 0 ≤ c-r by unfold r;linarith)]
set_option maxHeartbeats 3000000
/-- A direct supporting-functional certificate for the fifteen vertices. -/
theorem hull {u : Row} (fe : Feasible u) (f : Row) (B : ℝ)
    (bound : ∀ i, lin f (pt i) ≤ B) : lin f u ≤ B := by
  let x := (u 0+u 1-u 2-u 3)/2
  let y := (u 1+u 2-u 0-u 3)/2
  let z := (u 0+u 2-u 1-u 3)/2
  let m := (u 0+u 1+u 2+u 3)/2
  let d := (m-|x|-|y|-|z|)/2
  obtain ⟨a,h0,h1,h2,h3⟩ := fe
  have A0 := (a 0 (by decide)).2
  have A1 := (a 1 (by decide)).2
  have A2 := (a 2 (by decide)).2
  have A3 := (a 3 (by decide)).2
  have hp : |y|+|z| ≤ u 4 := by
    apply add_abs_le
    · rw [show y+z=u 2-u 3 by unfold y z;ring]; exact h2.1
    rw [show y-z=u 1-u 0 by unfold y z;ring, abs_sub_comm]; exact h0.1
  have hq : |x|+|z| ≤ u 5 := by
    apply add_abs_le
    · rw [show x+z=u 0-u 3 by unfold x z;ring,abs_sub_comm]; exact h3.1
    rw [show x-z=u 1-u 2 by unfold x z;ring]; exact h1.1
  have hp' : |x| ≤ m-u 4 := by rw [abs_le]; unfold x m; constructor <;> linarith only [h0.2,h2.2]
  have hq' : |y| ≤ m-u 5 := by rw [abs_le]; unfold y m; constructor <;> linarith only [h1.2,h3.2]
  have e0 : 0 ≤ B := by
    have h := bound 0
    rw [showV] at h
    change lin f (six 0 0 0 0 0 0) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e1 : f 0 + f 1 + f 5 ≤ B := by
    have h := bound 1
    rw [showV] at h
    change lin f (six 1 1 0 0 0 1) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e2 : f 1 + f 2 + f 4 ≤ B := by
    have h := bound 2
    rw [showV] at h
    change lin f (six 0 1 1 0 1 0) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e3 : f 2 + f 3 + f 5 ≤ B := by
    have h := bound 3
    rw [showV] at h
    change lin f (six 0 0 1 1 0 1) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e4 : f 0 + f 3 + f 4 ≤ B := by
    have h := bound 4
    rw [showV] at h
    change lin f (six 1 0 0 1 1 0) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e5 : f 0 + f 1 + f 2 + f 3 ≤ B := by
    have h := bound 5
    rw [showV] at h
    change lin f (six 1 1 1 1 0 0) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e6 : f 0 + f 2 + f 4 + f 5 ≤ B := by
    have h := bound 6
    rw [showV] at h
    change lin f (six 1 0 1 0 1 1) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e7 : f 1 + f 3 + f 4 + f 5 ≤ B := by
    have h := bound 7
    rw [showV] at h
    change lin f (six 0 1 0 1 1 1) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e8 : f 1 + f 2 + f 3 + f 4 + f 5 ≤ B := by
    have h := bound 8
    rw [showV] at h
    change lin f (six 0 1 1 1 1 1) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e9 : f 0 + f 2 + f 3 + f 4 + f 5 ≤ B := by
    have h := bound 9
    rw [showV] at h
    change lin f (six 1 0 1 1 1 1) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e10 : f 0 + f 1 + f 3 + f 4 + f 5 ≤ B := by
    have h := bound 10
    rw [showV] at h
    change lin f (six 1 1 0 1 1 1) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e11 : f 0 + f 1 + f 2 + f 4 + f 5 ≤ B := by
    have h := bound 11
    rw [showV] at h
    change lin f (six 1 1 1 0 1 1) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e12 : f 0 + f 1 + f 2 + f 3 + 2*f 4 ≤ B := by
    have h := bound 12
    rw [showV] at h
    change lin f (six 1 1 1 1 2 0) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e13 : f 0 + f 1 + f 2 + f 3 + 2*f 5 ≤ B := by
    have h := bound 13
    rw [showV] at h
    change lin f (six 1 1 1 1 0 2) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have e14 : f 0 + f 1 + f 2 + f 3 + 2*f 4 + 2*f 5 ≤ B := by
    have h := bound 14
    rw [showV] at h
    change lin f (six 1 1 1 1 2 2) ≤ B at h
    rw [lin6] at h
    norm_num [six] at h
    linarith only [h]
  have L := rem (d:=d) (a:=f 4) (b:=f 5) (p:=u 4-|y|-|z|) (q:=u 5-|x|-|z|)
    (by linarith only [hp]) (by unfold d; linarith only [hp'])
    (by linarith only [hq]) (by unfold d; linarith only [hq'])
    e5 e12 e13 (by linarith only [e14])
  rw [lin6]
  rcases le_total 0 x with ax|ax <;> rcases le_total 0 y with ay|ay <;>
    rcases le_total 0 z with az|az
  · refine combine (abs_nonneg x) (abs_nonneg y) (abs_nonneg z) e1 e2 e6 L e0 ?_ ?_
    · unfold d m; rw [abs_of_nonneg ax,abs_of_nonneg ay,abs_of_nonneg az]; unfold x y z; ring
    unfold d m; rw [abs_of_nonneg ax,abs_of_nonneg ay,abs_of_nonneg az]; unfold x y z
    exact Or.inr ⟨by linarith only [e11],by linarith only [A0,A1,A2,A3],
      by linarith only [A0,A1,A2,A3],by linarith only [A0,A1,A2,A3]⟩
  · refine combine (abs_nonneg x) (abs_nonneg y) (abs_nonneg z) e1 e2 e7 L e0 ?_ ?_
    · unfold d m; rw [abs_of_nonneg ax,abs_of_nonneg ay,abs_of_nonpos az]; unfold x y z; ring
    unfold d m; rw [abs_of_nonneg ax,abs_of_nonneg ay,abs_of_nonpos az]; unfold x y z
    exact Or.inl (by linarith only [A1])
  · refine combine (abs_nonneg x) (abs_nonneg y) (abs_nonneg z) e1 e4 e6 L e0 ?_ ?_
    · unfold d m; rw [abs_of_nonneg ax,abs_of_nonpos ay,abs_of_nonneg az]; unfold x y z; ring
    unfold d m; rw [abs_of_nonneg ax,abs_of_nonpos ay,abs_of_nonneg az]; unfold x y z
    exact Or.inl (by linarith only [A0])
  · refine combine (abs_nonneg x) (abs_nonneg y) (abs_nonneg z) e1 e4 e7 L e0 ?_ ?_
    · unfold d m; rw [abs_of_nonneg ax,abs_of_nonpos ay,abs_of_nonpos az]; unfold x y z; ring
    unfold d m; rw [abs_of_nonneg ax,abs_of_nonpos ay,abs_of_nonpos az]; unfold x y z
    exact Or.inr ⟨by linarith only [e10],by linarith only [A0,A1,A2,A3],
      by linarith only [A0,A1,A2,A3],by linarith only [A0,A1,A2,A3]⟩
  · refine combine (abs_nonneg x) (abs_nonneg y) (abs_nonneg z) e3 e2 e6 L e0 ?_ ?_
    · unfold d m; rw [abs_of_nonpos ax,abs_of_nonneg ay,abs_of_nonneg az]; unfold x y z; ring
    unfold d m; rw [abs_of_nonpos ax,abs_of_nonneg ay,abs_of_nonneg az]; unfold x y z
    exact Or.inl (by linarith only [A2])
  · refine combine (abs_nonneg x) (abs_nonneg y) (abs_nonneg z) e3 e2 e7 L e0 ?_ ?_
    · unfold d m; rw [abs_of_nonpos ax,abs_of_nonneg ay,abs_of_nonpos az]; unfold x y z; ring
    unfold d m; rw [abs_of_nonpos ax,abs_of_nonneg ay,abs_of_nonpos az]; unfold x y z
    exact Or.inr ⟨by linarith only [e8],by linarith only [A0,A1,A2,A3],
      by linarith only [A0,A1,A2,A3],by linarith only [A0,A1,A2,A3]⟩
  · refine combine (abs_nonneg x) (abs_nonneg y) (abs_nonneg z) e3 e4 e6 L e0 ?_ ?_
    · unfold d m; rw [abs_of_nonpos ax,abs_of_nonpos ay,abs_of_nonneg az]; unfold x y z; ring
    unfold d m; rw [abs_of_nonpos ax,abs_of_nonpos ay,abs_of_nonneg az]; unfold x y z
    exact Or.inr ⟨by linarith only [e9],by linarith only [A0,A1,A2,A3],
      by linarith only [A0,A1,A2,A3],by linarith only [A0,A1,A2,A3]⟩
  · refine combine (abs_nonneg x) (abs_nonneg y) (abs_nonneg z) e3 e4 e7 L e0 ?_ ?_
    · unfold d m; rw [abs_of_nonpos ax,abs_of_nonpos ay,abs_of_nonpos az]; unfold x y z; ring
    unfold d m; rw [abs_of_nonpos ax,abs_of_nonpos ay,abs_of_nonpos az]; unfold x y z
    exact Or.inl (by linarith only [A3])
end Square
