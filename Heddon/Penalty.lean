import Heddon.FullMiddle
open Real Finset
noncomputable section
namespace Square
lemma zz (x : ℝ) : tanh x^2 ≤ 1 := by rw [tanh_identity]; exact sub_le_self _ (sq_nonneg _)
lemma zzp {x : ℝ} (hx : 0 < x) : 0 < tanh x^2 := by
  rw [tanh_eq_sinh_div_cosh]; exact sq_pos_of_pos (div_pos (sinh_pos_iff.mpr hx) (cosh_pos _))
lemma Joff {n : ℝ} (hn : 3 ≤ n) (x : ℝ) :
    n*(2*log (cosh x) - J (1/4-1/(4*n^2)) x) ≤ 3/8*tanh x^2 := by
  have np : 0 < n := by linarith
  have cp := cosh_pos x
  have h : 0 < 1 - tanh x^2/n^2 := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]; nlinarith [zz x]
  have eq : 1 + 4*(1/4-1/(4*n^2))*sinh x^2 = cosh x ^ 2 * (1-tanh x^2/n^2) := by
    rw [tanh_eq_sinh_div_cosh,div_pow]
    field_simp
    nlinarith [congrArg (fun a => n^2*a) (cosh_sq_sub_sinh_sq x)]
  rw [J,eq, log_mul (by positivity) h.ne',log_pow]
  norm_num
  linarith [odd_penalty hn (sq_nonneg _) (zz x)]
lemma Jfull (x : ℝ) : J (1/4) x = 2*log (cosh x) := by
  unfold J
  rw [show 1+4*(1/4)*sinh x^2=cosh x^2 by linarith [cosh_sq_sub_sinh_sq x],log_pow]
  norm_num
lemma Jpen {m : ℕ} (hm : 3 ≤ m) (x : ℝ) :
    m*(2*log (cosh x)-J (αm m) x) ≤ 3/8*tanh x^2 := by
  by_cases h : m%2=0
  · rw [coeff_even (by omega : 0 < m) h,Jfull,sub_self,mul_zero]; positivity
  rw [coeff_odd (by omega : 0 < m) (by omega)]
  exact Joff (by exact_mod_cast hm) x
lemma matchPen {m : ℕ} (hm : 3 ≤ m) (x : ℝ) :
    m*(2*t*log (cosh x)-M (αm m) x) ≤ 3*t/8*tanh x^2 := by
  unfold M
  linarith only [mul_le_mul_of_nonneg_left (Jpen hm x) tp.le]
lemma sideIdeal (x : ℝ) : 2*log ((exp x+1)/2)-x = 2*log (cosh (x/2)) := by
  have e : (exp x+1)/2 = exp (x/2)*cosh (x/2) := by
    rw [cosh_eq,mul_div_assoc',mul_add,← exp_add,← exp_add,add_neg_cancel,exp_zero,add_halves]
  rw [e,log_mul (exp_pos _).ne' (cosh_pos _).ne',log_exp];ring
lemma sidePen {m : ℕ} (hm : 3 ≤ m) (x : ℝ) :
    m*(2*log ((exp x+1)/2)-x-S (αm m) (βm m) x) ≤ 3/8 := by
  rw [sideIdeal,S]
  by_cases h : m%4 = 2
  · rw [coeff_even (by omega : 0 < m) (by omega),Jfull,coeff_shift hm h]
    have hp : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
    have e : 4*((m:ℝ)/2)^2=(m:ℝ)^2 := by ring
    have j := Joff (show 3 ≤ (m:ℝ)/2 by linarith) (x/2)
    rw [e] at j
    have h' : s ≤ 1/2 := by unfold s; linarith [tp]
    linarith only [mul_le_mul_of_nonneg_left (show (m:ℝ)/2*(2*log (cosh (x/2))-
      J (1/4-1/(m:ℝ)^2) (x/2)) ≤ 3/8 by linarith [zz (x/2)]) sp.le,h']
  have e : βm m = αm m := by simp [βm,αm,h]
  rw [e]; linarith only [Jpen hm (x/2),zz (x/2)]
lemma drop_sum {m : ℕ} [NeZero m] {Y : Rows m} {x c U B D : ℝ} {r : Row}
    (upper : ∀ j, H x c r (row Y j) ≤ U)
    (drop : ∃ j, H x c r (row Y j) < U-D)
    (pen : m*(U-B) ≤ D) : N Y c x < B := by
  obtain ⟨j,hj⟩ := drop
  have h : (∑ i, H x c r (row Y i)) < ∑ i : Fin m, (U - if i=j then D else 0) := by
    apply sum_lt_sum
    · intro i _; split
      · subst i; exact hj.le
      simpa using upper i
    exact ⟨j,mem_univ _,by simpa using hj⟩
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',if_pos (mem_univ _)] at h
  have b := tangent Y c x r
  apply (mul_lt_mul_iff_right₀ (mp m)).mp
  unfold row at h
  linarith
end Square
