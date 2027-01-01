import Heddon.Select
open Real Finset
noncomputable section
namespace Square
variable {m : ℕ} [NeZero m]
lemma tangent_lower (f g : Fin m → ℝ) (j : Fin m) (same : ∀ l, l ≠ j → f l = g l) :
    exp (f j-log (Z f))*(g j-f j) ≤ logMean g-logMean f := by
  have H : (∑ i, (exp (f i-log (Z f))*(g i-f i) +
      exp (f i-log (Z f))*(1+log (Z f)-log (Z g)))) ≤ ∑ i, exp (g i-log (Z g)) := by
    apply sum_le_sum; intro i _
    have b := mul_le_mul_of_nonneg_left
      (add_one_le_exp (g i-log (Z g)-(f i-log (Z f)))) (exp_pos (f i-log (Z f))).le
    rw [← exp_add,add_sub_cancel] at b
    linarith
  rw [sum_add_distrib,← sum_mul,normalized,normalized] at H
  rw [sum_eq_single j] at H
  · unfold logMean;linarith
  · intro i _ g;rw [same i g,sub_self,mul_zero]
  simp
def slope (Y : Rows m) (j : Fin m) (x : ℝ) : Row :=
  fun i => w i * exp (x*Y i j-log (Z fun l => x*Y i l)) * x
lemma support (Y W : Rows m) (j : Fin m) (c x : ℝ)
    (same : ∀ i l, l ≠ j → Y i l = W i l)
    (h : lin (slope Y j x) (row Y j) ≤ lin (slope Y j x) (row W j)) :
    N Y c x ≤ N W c x := by
  have d : lin (slope Y j x) (row W j) - lin (slope Y j x) (row Y j) ≤
      N W c x - N Y c x := by
    simp only [N,agg,cost,lin,sub_sub_sub_cancel_right,← sum_sub_distrib]
    apply sum_le_sum; intro i _
    have b := tangent_lower (fun l => x*Y i l) (fun l => x*W i l) j
      (fun l h => congrArg (x*·) (same i l h))
    dsimp only [row,slope] at *
    linarith only [mul_le_mul_of_nonneg_left b (wp i).le]
  linarith
lemma strict_support (hm : 3 ≤ m) (Y W : Rows m) (j : Fin m) (c : ℝ) {x : ℝ} (hx : 0 < x)
    (same : ∀ i l, l ≠ j → Y i l = W i l)
    (diff : row Y j ≠ row W j)
    (h : lin (slope Y j x) (row Y j) ≤ lin (slope Y j x) (row W j)) :
    N Y c x < N W c x := by
  let U : Rows m := fun i l => 1/2*Y i l+1/2*W i l
  have L : N Y c x ≤ N U c x := by
    apply support Y U j
    · intro i l hl; unfold U;rw [same i l hl];ring
    change _ ≤ lin _ (fun i => 1/2*row Y j i+1/2*row W j i)
    rw [linmix];linarith
  obtain ⟨l,hl⟩ := Fintype.exists_ne_of_one_lt_card (α:=Fin m) (by simp;omega) j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
  have B : N U c x < 1/2*N Y c x+1/2*N W c x :=
    row_strict Y W (by norm_num) (by norm_num) (by norm_num) hx
      ⟨l,fun k => same k l hl⟩ ⟨i,j,hi⟩
  linarith
def Ready (Y : Rows m) (c : ℝ) := ∀ j, Feasible (row Y j) ∧ cost (row Y j) ≤ c
lemma cut_ok {c : ℝ} {y : Row} (h : Cut c y) : Feasible y ∧ cost y = c := by
  rcases h with ⟨i,rfl,rfl⟩|⟨i,j,a,b,rfl⟩
  · exact ⟨feasibleV i,key_cost i⟩
  have hr := weightIn (a.trans b) a.le b.le
  exact ⟨mix_ok (sub_nonneg.mpr hr.2) hr.1 (by ring) (feasibleV i) (feasibleV j),
    cross_cost (level_inc.lt_iff_lt.mp (a.trans b)) _⟩
theorem reduce_rows (hm : 3 ≤ m) {x c : ℝ} (hx : 0 < x) (hu : c ≤ level 6)
    {Y : Rows m} (h : Ready Y c) (s : Finset (Fin m)) :
    ∃ Z : Rows m, Ready Z c ∧ (∀ j ∈ s, Cut c (row Z j)) ∧ (Z=Y ∨ N Y c x < N Z c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Y,h,by simp,Or.inl rfl⟩
  | @insert j S hj ih =>
    obtain ⟨U,r,k,u⟩ := ih
    by_cases v : Cut c (row U j)
    · exact ⟨U,r,fun i hi => (mem_insert.mp hi).elim (fun g => g.symm ▸ v) (k i),u⟩
    obtain ⟨z,hz,l⟩ := choose_row (r j).1 (r j).2 hu (slope U j x)
      (fun i => mul_nonneg (mul_nonneg (wp i).le (exp_pos _).le) hx.le)
    let W : Rows m := fun i n => if n=j then z i else U i n
    have e : row W j = z := by funext i;simp [row,W]
    have f (n) (hn : n ≠ j) : row W n = row U n := by funext i;simp [row,W,hn]
    refine ⟨W,?_,?_,Or.inr ?_⟩
    · intro n
      by_cases b : n=j
      · rw [b,e];exact ⟨(cut_ok hz).1,(cut_ok hz).2.le⟩
      rw [f n b];exact r n
    · intro n hn
      rcases mem_insert.mp hn with rfl|b
      · rw [e]; exact hz
      rw [f n (fun he => hj (he ▸ b))]; exact k n b
    have diff : row U j ≠ row W j := by rw [e]; exact fun g => v (g.symm ▸ hz)
    rw [← e] at l
    have b := strict_support hm U W j c hx (fun i n hn => by simp [W,hn]) diff l
    exact (u.elim (fun e => by rw [←e]) le_of_lt : N Y c x ≤ N U c x).trans_lt b
end Square
