import Heddon.Family
open Real
noncomputable section
namespace Square
def Sharp (x y : ℝ) (P : Prop) := x ≤ y ∧ (x=y ↔ P)
lemma Sharp.pos {x y c : ℝ} {P : Prop} (h : Sharp x y P) (p : 0<c) :
    Sharp (c*x) (c*y) P := by
  exact ⟨mul_le_mul_of_nonneg_left h.1 p.le, (mul_right_inj' p.ne').trans h.2⟩
lemma Sharp.add {x y u v : ℝ} {P Q : Prop} (h : Sharp x y P) (g : Sharp u v Q) :
    Sharp (x+u) (y+v) (P ∧ Q) := by
  refine ⟨add_le_add h.1 g.1,?_⟩
  rw [← h.2,← g.2]
  constructor
  · intro e;constructor <;> linarith [h.1,g.1]
  rintro ⟨rfl,rfl⟩;rfl
lemma Sharp.iff {x y : ℝ} {P Q : Prop} (h : Sharp x y P) (e : P ↔ Q) :
    Sharp x y Q := ⟨h.1,h.2.trans e⟩
def Balanced (m q : ℕ) := m ≤ 2*q+1 ∧ 2*q ≤ m+1
def Next (m q : ℕ) := 2*q+2=m ∨ m+2=2*q
def OptimalSide (m u v w : ℕ) :=
  if m%4=2 then
    (Next m u ∧ Balanced m v ∨ Balanced m u ∧ Next m v) ∧ Balanced m w
  else (Balanced m u ∧ Balanced m v) ∧ Balanced m w
lemma cGap {m q g : ℕ} (hm : 3 ≤ m) (h : 2*q+g ≤ m ∨ m+g ≤ 2*q) :
    Sharp (coeff m q) (1/4-(g:ℝ)^2/(4*(m:ℝ)^2)) (2*q+g=m ∨ m+g=2*q) := by
  have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ)<m := by linarith
  have p : 0 < 4*(m:ℝ)^2 := by positivity
  have w : (0:ℝ) ≤ g := by positivity
  rw [coeff_formula (by omega : 0<m)]
  unfold Sharp
  rw [sub_le_sub_iff_left, div_le_div_iff_of_pos_right p, sub_right_inj,div_left_inj' p.ne']
  rcases h with h|h
  · have e : 2*(q:ℝ)+g ≤ m := by exact_mod_cast h
    constructor
    · nlinarith
    constructor
    · intro k
      left
      have hh : 2*(q:ℝ)+g=m := by nlinarith
      exact_mod_cast hh
    intro k
    have hh : 2*(q:ℝ)+g=m := by exact_mod_cast (show 2*q+g=m by omega)
    rw [show (m:ℝ)-2*q=g by linarith]
  have e : (m:ℝ)+g ≤ 2*q := by exact_mod_cast h
  constructor
  · nlinarith
  constructor
  · intro k
    right
    have hh : (m:ℝ)+g=2*q := by nlinarith
    exact_mod_cast hh
  intro k
  have hh : (m:ℝ)+g=2*q := by exact_mod_cast (show m+g=2*q by omega)
  rw [show (m:ℝ)-2*q= -(g:ℝ) by linarith,neg_sq]
lemma cAlpha {m : ℕ} (hm : 3 ≤ m) (q : ℕ) : Sharp (coeff m q) (αm m) (Balanced m q) := by
  unfold Balanced
  by_cases he : m%2=0
  · rw [coeff_even (by omega : 0<m) he]
    have h := cGap (q:=q) (g:=0) hm (by omega)
    simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero] at h
    exact h.iff (by omega)
  rw [coeff_odd (by omega : 0<m) (by omega)]
  have h := cGap (q:=q) (g:=1) hm (by omega)
  simp only [Nat.cast_one,one_pow] at h
  exact h.iff (by omega)
lemma cBeta {m q : ℕ} (hm : 3 ≤ m) (h : m%4=2) (hu : ¬Balanced m q) :
    Sharp (coeff m q) (βm m) (Next m q) := by
  unfold Balanced at hu
  rw [coeff_shift hm h]
  have g := cGap (q:=q) (g:=2) hm (by omega)
  have p : (0:ℝ) < m := by exact_mod_cast (by omega : 0<m)
  rw [show (1:ℝ)/(m:ℝ)^2 = ((2:ℕ):ℝ)^2/(4*(m:ℝ)^2) by push_cast;field_simp;ring]
  exact g
lemma Jmono {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (h : a < b) :
    J a x < J b x := by
  have g := sinh_pos_iff.mpr hx
  unfold J; apply log_lt_log (by positivity)
  linarith [mul_lt_mul_of_pos_right h (sq_pos_of_pos g)]
lemma Jsharp {m q : ℕ} (hu : q ≤ m) {x b : ℝ} {P : Prop} (hx : 0 < x)
    (h : Sharp (coeff m q) b P) : Sharp (J (coeff m q) x) (J b x) P := by
  rcases h.1.eq_or_lt with e|e
  · exact ⟨by rw [e],iff_of_true (by rw [e]) (h.2.mp e)⟩
  have hn : 0 ≤ (m:ℝ)-q := sub_nonneg.mpr (by exact_mod_cast hu)
  have g := Jmono hx (by unfold coeff;positivity) e
  exact ⟨g.le,iff_of_false g.ne (fun j => e.ne (h.2.mpr j))⟩
lemma pairBest {m : ℕ} [NeZero m] (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x) (a : Fin m → Bool) :
    Sharp (N (pairs a) (level 5) x) (M (αm m) x) (Balanced m (cnt a)) := by
  rw [pairsN]
  exact (Jsharp (cnt_le a) hx (cAlpha hm _)).pos tp
lemma sideBest {m : ℕ} [NeZero m] (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x)
    (a b : Fin m → Bool) : Sharp (N (edges a b) (level 1) x) (S (αm m) (βm m) x)
    (OptimalSide m (cnt a) (cnt b) (cnt (diffB a b))) := by
  rw [edgesN,OptimalSide]
  have hx' : 0 < x/2 := by positivity
  have A := (Jsharp (cnt_le a) hx' (cAlpha hm _)).pos sp
  have B := (Jsharp (cnt_le b) hx' (cAlpha hm _)).pos sp
  have C := (Jsharp (cnt_le (diffB a b)) hx' (cAlpha hm _)).pos tp
  have e : S (αm m) (βm m) x = s*J (βm m) (x/2)+s*J (αm m) (x/2)+t*J (αm m) (x/2) := by
    unfold S s; ring
  rw [e]
  split
  next h =>
    by_cases u : Balanced m (cnt a)
    · by_cases v : Balanced m (cnt b)
      · obtain ⟨n,hn⟩ := countEven a b
        have w : ¬Balanced m (cnt (diffB a b)) := by unfold Balanced at *; omega
        have D := (Jsharp (cnt_le (diffB a b)) hx' (cBeta hm h w)).pos tp
        have p : (0:ℝ) < m := by exact_mod_cast (by omega : 0<m)
        have f : βm m < αm m := by
          rw [coeff_shift hm h,coeff_even (by omega : 0<m) (by omega)]
          exact sub_lt_self _ (by positivity)
        have j := Jmono hx' (show 0 ≤ βm m by linarith [(counts hm).sideLower]) f
        have s' : s < t := by unfold s;linarith [t_bounds.1]
        have g := mul_pos (sub_pos.mpr s') (sub_pos.mpr j)
        have l := ((A.add B).add D).1
        exact ⟨by linarith only [g,l],iff_of_false (by intro k;linarith only [g,l,k])
          (fun q => w q.2)⟩
      rw [add_comm (s*J (βm m) (x/2))]
      have D := (Jsharp (cnt_le b) hx' (cBeta hm h v)).pos sp
      exact ((A.add D).add C).iff (by tauto)
    have D := (Jsharp (cnt_le a) hx' (cBeta hm h u)).pos sp
    exact ((D.add B).add C).iff (by tauto)
  next h =>
    rw [show βm m=αm m by simp [αm,βm,h]]
    exact (A.add B).add C
end Square
