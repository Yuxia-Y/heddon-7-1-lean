import Heddon.Penalty
open Real Finset
noncomputable section
namespace Square
def Pure (k : K) (y : Row) := ∃ i, key i = k ∧ y = pt i
def InFamily {m : ℕ} (k : K) (Y : Rows m) := ∀ j, Pure k (row Y j)
lemma exp34 : exp 3.4 < 32 := by
  have h := (Box.Hdec (n:=3400) (x:=3.4) (by norm_num)).ex (Box.Hlit (n:=0) (x:=0)
    (by norm_num)) (by norm_num)
  rw [sub_zero] at h
  exact h.lt (Box.Hlit (n:=32) (by norm_num)) (by decide +kernel)
lemma sideDrop {x : ℝ} (hx : 32 < exp x) {y : Row} (hc : Candidate 1 y) (hu : ¬Pure 1 y) :
    H x 1 (fun _ => log ((exp x+1)/2)) y < 2*log ((exp x+1)/2)-x-2/5 := by
  obtain ⟨fe,pr⟩ := cand_ok hc
  rw [price1] at pr
  have eq : cost (fun i => exp (3.4*y i-3.4)) < 0.8 := by
    obtain ⟨i,j,a,b,rfl⟩ := hc.resolve_left hu
    have h0 := Box.Hdec (n:=3400) (x:=3.4) (by norm_num)
    exact (Box.chi_ok h0 (r:=fun _ => Box.dec 3400) (fun _ => h0) (Box.interp a b)
      (by norm_num) (range2 fe)).lt (Box.Hdec (n:=800) (by norm_num)) (Box.fromX Box.si a b)
  have g : 3.4 < x := exp_lt_exp.mp (exp34.trans hx)
  have U : cost (fun i => exp (x*y i-log ((exp x+1)/2))) ≤
      2 * cost (fun i => exp (3.4*y i-3.4)) := by
    unfold cost; rw [mul_sum]; apply sum_le_sum; intro i _
    dsimp only
    rw [mul_left_comm 2 (w i)]
    apply mul_le_mul_of_nonneg_left _ (wp i).le
    have cap' := (bounds_of_faces fe i).2
    rw [pr,show cap 1 i = 1 by unfold cap;split <;>rfl] at cap'
    have e : exp (x*y i-x) ≤ exp (3.4*y i-3.4) := exp_le_exp.mpr (by nlinarith)
    apply le_trans _ (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2))
    rw [exp_sub,exp_log (by positivity),exp_sub,← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (exp_pos _)).mpr
    linarith [exp_pos (x*y i)]
  rw [H_form];linarith
lemma sideMixed {m : ℕ} [NeZero m] (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x) {Y : Rows m}
    (hc : ∀ j, Candidate 1 (row Y j)) (hn : ¬InFamily 1 Y) :
    N Y (level 1) x < best m x := by
  rw [price1]
  have fe (j) := (cand_ok (hc j)).1
  have pr (j) := (cand_ok (hc j)).2.trans price1
  rcases le_or_gt (exp x) 32 with h|h
  · exact (exclude_one_to_32 hm fe pr hx h).trans_le (le_max_left _ _)
  unfold InFamily at hn
  obtain ⟨j,hj⟩ := not_forall.mp hn
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  exact drop_sum (fun i => side_row (fe i) (pr i) x) ⟨j,sideDrop h (hc j) hj⟩
    (by linarith [sidePen hm x])
def Regular (y : Row) := (∀ i : Fin 6, i.val < 4 → 1/4 ≤ y i) ∧
    (∀ i : Fin 6, 4 ≤ i.val → 1 ≤ y i ∧ y i ≤ 7/4) ∧ y 4+y 5 ≤ 17/6
lemma middlePoint : cross 5 14 (level 5) = fun _ => 1 := by
  have e : (level 5-level (key 5))/(level (key 14)-level (key 5)) = 1/2 := by
    have g := sub_pos.mpr (level_inc (show key 5 < key 14 by decide))
    rw [div_eq_iff g.ne']
    change level 5 - level 2 = 1/2*(level 6-level 2)
    rw [price5,show level 2=price .two from level_price .two,
      show level 6=2*√2 by rw [level_eval]; rfl]
    unfold price s t; ring
  funext n
  unfold cross; rw [e, showV, showV]
  change (1-1/2)*six 1 1 1 1 0 0 n+1/2*six 1 1 1 1 2 2 n=1
  fin_cases n <;> norm_num [six]
lemma regular {y : Row} (hc : Candidate 5 y) (hn : ¬ Pure 5 y) : Regular y := by
  obtain ⟨i,j,h,g,rfl⟩ := hc.resolve_left hn
  have j14 := key6 j ((show ∀ n : K, 5 < n → n = 6 by decide) (key j) g)
  subst j
  by_cases hi : i=5
  · subst i; rw [middlePoint]; unfold Regular; norm_num
  have h1 := List.all_eq_true.mp Box.mc i (List.mem_finRange i)
  rw [if_pos ⟨h,hi⟩, Box.matchB,Bool.and_eq_true] at h1
  have f := Box.interp h g
  refine ⟨?_,?_,?_⟩
  · intro n h4
    have p := List.all_eq_true.mp h1.1 n (List.mem_finRange n)
    rw [if_pos h4] at p
    exact (Box.Hdec (n:=250) (by norm_num)).le (f n) p
  · intro n h4
    have p := List.all_eq_true.mp h1.1 n (List.mem_finRange n)
    rw [if_neg (not_lt.mpr h4),Bool.and_eq_true] at p
    exact ⟨(Box.Hlit (n:=1) (by norm_num)).le (f n) p.1,
      (f n).le (Box.Hdec (n:=1750) (by norm_num)) p.2⟩
  have l := ((Box.hh 6).times ((f 4).add (f 5))).le (Box.hh 17) h1.2
  norm_num at l
  linarith
end Square
