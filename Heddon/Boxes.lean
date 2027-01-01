import Heddon.Base
import Mathlib.Tactic.FinCases
open Real Finset
namespace Square
namespace Box
abbrev I := ℕ × ℕ
abbrev D := Replay.D
noncomputable def val (n : ℕ) : ℝ := (n : ℝ) / D
def Has (b : I) (x : ℝ) := val b.1 ≤ x ∧ x ≤ val b.2
def lit (n : ℕ) : I := (n*D,n*D)
def dec (n : ℕ) : I := (n*100000000000,n*100000000000)
def plus (a b : I) : I := (a.1+b.1,a.2+b.2)
def sub (a b : I) : I := (a.1-b.2,a.2-b.1)
def mul (a b : I) : I := (a.1*b.1/D,Replay.up (a.2*b.2) D)
def quot (a b : I) : I := (a.1*D/b.2,Replay.up (a.2*D) b.1)
def lt (a b : I) := decide (a.2 < b.1)
def le (a b : I) := decide (a.2 ≤ b.1)
def e (a b : I) : I := (0, Replay.expo (min a.2 (20*D)) b.1)
lemma vp (n : ℕ) : 0 ≤ val n := by unfold val; positivity
lemma vD : (0:ℝ) < D := Replay.Dpos
lemma vl {a b : ℕ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) vD.le
lemma vl' {a b : ℕ} (h : a < b) : val a < val b :=
  (div_lt_div_iff_of_pos_right vD).mpr (by exact_mod_cast h)
lemma hh (n : ℕ) : Has (lit n) n := by simp [Has,lit,val,D,Replay.D]
lemma hd (n : ℕ) : Has (dec n) ((n:ℝ)/1000) := by
  have h : val (n * 100000000000) = (n:ℝ)/1000 := by unfold val D Replay.D; push_cast; ring
  exact ⟨h.le,h.ge⟩
variable {a b : I} {x y : ℝ}
lemma Has.nn (ha : Has a x) : 0 ≤ x := (vp _).trans ha.1
lemma Has.lt (ha : Has a x) (hb : Has b y) (h : Box.lt a b = true) : x < y :=
  ha.2.trans_lt ((vl' (of_decide_eq_true h)).trans_le hb.1)
lemma Has.le (ha : Has a x) (hb : Has b y) (h : Box.le a b = true) : x ≤ y :=
  ha.2.trans ((vl (of_decide_eq_true h)).trans hb.1)
lemma Has.add (ha : Has a x) (hb : Has b y) : Has (plus a b) (x+y) := by
  have h (u v : ℕ) : val (u+v) = val u + val v := by simp [val,add_div]
  simp only [Has,plus,h]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩
lemma vs (a b : ℕ) : val (a-b) = max (val a - val b) 0 := by
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (sub_nonpos.mpr (vl h))]; simp [val]
  rw [max_eq_left (sub_nonneg.mpr (vl h))]
  simp [val,Nat.cast_sub h,sub_div]
lemma Has.trunc (ha : Has a x) (hb : Has b y) : Has (sub a b) (max (x-y) 0) := by
  simp only [Has,sub,vs]
  exact ⟨max_le_max (sub_le_sub ha.1 hb.2) le_rfl,max_le_max (sub_le_sub ha.2 hb.1) le_rfl⟩
lemma Has.minus (ha : Has a x) (hb : Has b y) (h : y ≤ x) : Has (sub a b) (x-y) := by
  simpa [max_eq_left (sub_nonneg.mpr h)] using ha.trunc hb
lemma lower (a b : ℕ) : val (a/b) ≤ (a:ℝ)/b/D :=
  div_le_div_of_nonneg_right Nat.cast_div_le vD.le
lemma upper (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b/D ≤ val (Replay.up a b) := by
  apply div_le_div_of_nonneg_right _ vD.le
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  exact_mod_cast Replay.up_correct _ _ hb
lemma Has.times (ha : Has a x) (hb : Has b y) : Has (mul a b) (x*y) := by
  have h (u v : ℕ) : ((u*v:ℕ):ℝ)/D/D = val u * val v := by unfold val; push_cast; ring
  refine ⟨(lower (a.1*b.1) D).trans ?_, le_trans ?_ (upper (a.2*b.2) D (by decide))⟩
  · rw [h]; exact mul_le_mul ha.1 hb.1 (vp _) ha.nn
  · rw [h]; exact mul_le_mul ha.2 hb.2 hb.nn (vp _)
lemma Has.ratio (ha : Has a x) (hb : Has b y) (h : 0 < b.1) :
    Has (quot a b) (x/y) := by
  have he (u v : ℕ) : ((u*D:ℕ):ℝ)/v/D = val u / val v := by
    unfold val; push_cast; have := vD
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; field_simp
  have hp : 0 < val b.1 := div_pos (by exact_mod_cast h) vD
  refine ⟨(lower (a.1*D) b.2).trans ?_, le_trans ?_ (upper (a.2*D) b.1 h)⟩
  · rw [he]; exact div_le_div₀ ha.nn ha.1 (hp.trans_le hb.1) hb.2
  · rw [he]; exact div_le_div₀ (vp _) ha.2 hp hb.1
lemma Has.ex (ha : Has a x) (hb : Has b y) (h : x ≤ 20) : Has (e a b) (exp (x-y)) := by
  refine ⟨by simp [val,e,(exp_pos _).le], Replay.expo_correct _ _ ?_ ?_⟩
  · have hh := min_le_right a.2 (20*D)
    unfold D Replay.D at *; omega
  rw [sub_div]
  apply sub_le_sub _ hb.1
  change x ≤ val (min a.2 (20*D))
  rcases le_total a.2 (20*D) with h'|h'
  · rw [min_eq_left h']; exact ha.2
  rw [min_eq_right h']
  norm_num [val,D,Replay.D]; exact h
def tot (f : Fin 6 → I) : I :=
  plus (f 0) (plus (f 1) (plus (f 2) (plus (f 3) (plus (f 4) (f 5)))))
lemma total {f : Fin 6 → I} {u : Row} (h : ∀ i, Has (f i) (u i)) :
    Has (tot f) (∑ i, u i) := by
  simp [Fin.sum_univ_succ]
  exact (h 0).add ((h 1).add ((h 2).add ((h 3).add ((h 4).add (h 5)))))
def sb : I := (29289321881345,29289321881345+1)
def tb : I := (41421356237309,41421356237309+1)
lemma wt : Has tb t ∧ Has sb s := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h' := Real.sqrt_nonneg (2:ℝ)
  norm_num [Has,val,sb,tb,D,Replay.D,s,t]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith
def wb (i : Fin 6) := if i.val < 4 then sb else tb
lemma hw (i : Fin 6) : Has (wb i) (w i) := by
  unfold wb w; split; exact wt.2; exact wt.1
abbrev R := Fin 6 → I
def dot (f : R) := tot fun i => mul (wb i) (f i)
lemma dotH {f : R} {u : Row} (h : ∀ i, Has (f i) (u i)) : Has (dot f) (cost u) :=
  total fun i => (hw i).times (h i)
end Box
end Square
