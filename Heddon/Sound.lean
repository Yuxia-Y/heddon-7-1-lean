import Heddon.Menu
open Real Finset
noncomputable section
namespace Square
lemma H_eq (x c : ℝ) (r y : Row) : H x c r y =
    cost r + cost (fun i => exp (x*y i-r i)) - 2 - c*x := by
  simp only [H,cost,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_one,mass]
namespace Box
lemma Hlit {n : ℕ} {x : ℝ} (e : (n:ℝ) = x) : Has (lit n) x := e ▸ hh n
lemma Hdec {n : ℕ} {x : ℝ} (e : (n:ℝ)/1000 = x) : Has (dec n) x := e ▸ hd n
lemma pow2 {b : I} {x : ℝ} (h : Has b x) : Has (quad b) (x^2) := by
  rw [sq]; exact h.times h
lemma pow3 {b : I} {x : ℝ} (h : Has b x) : Has (cube b) (x^3) := by
  rw [show x^3=x^2*x by ring]; exact (pow2 h).times h
lemma mom_ok {c : I} {z : ℝ} {r : R} {y : Row}
    (hc : Has c z) (hr : ∀ i, Has (r i) (y i)) (hm : moment c r = true) :
    bound z y ≤ 1/3 := by
  have half : Has (mul c (dec 500)) (z/2) := by
    rw [show z/2=z*0.5 by ring]; exact hc.times (Hdec (by norm_num))
  let a := fun i => sub (r i) (mul c (dec 500))
  let b := fun i => sub (mul c (dec 500)) (r i)
  let q := fun i => plus (quad (a i)) (quad (b i))
  have p (i) : Has (a i) (max (centered z y i) 0) := (hr i).trunc half
  have n (i) : Has (b i) (max (-centered z y i) 0) := by
    unfold centered; rw [neg_sub]; exact half.trunc (hr i)
  have Q (i) : Has (q i) (centered z y i ^ 2) := by
    have u := (pow2 (p i)).add (pow2 (n i))
    have E (v : ℝ) : max v 0 ^ 2 + max (-v) 0 ^ 2 = v^2 := by
      rcases le_total 0 v with hl|hl
      · rw [max_eq_left hl,max_eq_right (neg_nonpos.mpr hl)];ring
      rw [max_eq_right hl,max_eq_left (neg_nonneg.mpr hl)];ring
    rw [E] at u; exact u
  have u := (dotH (fun i => pow3 (p i))).trunc (dotH (fun i => pow3 (n i)))
  have e3 : cost (fun i => max (centered z y i) 0 ^ 3) -
      cost (fun i => max (-centered z y i) 0 ^ 3) = mom 3 z y := by
    unfold mom cost; rw [← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    dsimp only
    rcases le_total 0 (centered z y i) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)];ring
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)];ring
  rw [e3] at u
  have q2 : Has (dot q) (mom 2 z y) := dotH Q
  have q4 : Has (dot (fun i => quad (q i))) (mom 4 z y) := by
    apply dotH; intro i; rw [show centered z y i ^ 4 = (centered z y i ^ 2)^2 by ring]
    exact pow2 (Q i)
  have hh' := ((((hh 600).times q2).add ((hh 140).times u)).add ((hh 49).times q4)).le (hh 400) hm
  norm_num at hh'
  unfold bound; linarith
lemma chi_ok {r Y : R} {u y : Row} {l : I} {x : ℝ}
    (hx : Has l x) (hr : ∀ i, Has (r i) (u i)) (hy : ∀ i, Has (Y i) (y i))
    (hl : x ≤ 6) (hu : ∀ i, y i ≤ 2) :
    Has (chi l r Y) (cost (fun i => exp (x*y i-u i))) := by
  apply dotH; intro i
  exact (hx.times (hy i)).ex (hr i)
    (by linarith [mul_le_mul_of_nonneg_left (hu i) hx.nn])
lemma evalH {r : R} {y : Row} {c : I} {z : ℝ}
    (hc : Has c z) (hy : ∀ i, Has (r i) (y i)) (hu : ∀ i, y i ≤ 2)
    {l a b f : ℕ} (test : testH c r l a b f = true)
    {x A B F : ℝ} (hx : (l:ℝ)/1000=x) (ha : (a:ℝ)/1000=A)
    (hb : (b:ℝ)/1000=B) (hf : (f:ℝ)/1000=F) (hl : x ≤ 6) :
    H x z (ref A B) y < F := by
  have hr (i) : Has (refB (dec a) (dec b) i) (ref A B i) := by
    unfold refB ref; split; exact Hdec ha; exact Hdec hb
  have bound' := ((dotH hr).add (chi_ok (Hdec hx) hr hy hl hu)).lt
    (((Hlit (n:=2) (x:=2) (by norm_num)).add (hc.times (Hdec hx))).add (Hdec hf)) test
  rw [H_eq]; linarith
end Box
end Square
