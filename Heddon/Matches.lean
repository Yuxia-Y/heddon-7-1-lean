import Heddon.Ends
open Real Finset
noncomputable section
namespace Square
def mr (x : ℝ) := ref x (x+log (cosh x))
def chiM (x : ℝ) (y : Row) := cost (fun i => exp (x*y i-mr x i))
lemma matchForm (x : ℝ) (y : Row) :
    H x 2 (mr x) y = 2*t*log (cosh x) -2+chiM x y := by
  rw [H_eq]; change cost (mr x)+chiM x y-2-2*x=_
  rw [cost6];norm_num [mr,ref,s]; ring
lemma matchChi (x : ℝ) (y : Row) :
    chiM x y = s*(exp ((1-y 0)*(-x)) + exp ((1-y 1)*(-x)) +
      exp ((1-y 2)*(-x)) + exp ((1-y 3)*(-x)))+
     t*(cosh x)⁻¹*(exp ((y 4-1)*x)+exp ((y 5-1)*x)) := by
  have a (z : ℝ) : exp (x*z-x)=exp ((1-z)*(-x)) := by congr 1; ring
  have b (z : ℝ) : exp (x*z-(x+log (cosh x)))=(cosh x)⁻¹*exp ((z-1)*x) := by
    rw [←sub_sub,exp_sub,exp_log (cosh_pos x),div_eq_inv_mul,
      show x*z-x=(z-1)*x by ring]
  rw [chiM,cost6]
  norm_num [mr,ref,a,b];ring
lemma matchPure {y : Row} (h : Pure 5 y) (x : ℝ) :
    H x 2 (mr x) y = 2*t*log (cosh x) := by
  obtain ⟨i,g,rfl⟩ := h
  have e : i=12 ∨ i=13 := by revert g; fin_cases i <;> decide
  have q : t*(cosh x)⁻¹*(exp x + exp (-x)) = 2*t := by
    rw [show exp x+exp (-x) = 2*cosh x by rw [cosh_eq]; ring]
    have p := cosh_pos x
    field_simp
  rw [matchForm,matchChi,showV,sub_add_eq_add_sub]
  apply (sub_eq_iff_eq_add.mpr _)
  apply congrArg (fun z => 2*t*log (cosh x)+z)
  have c : 4*s+2*t=2 := by unfold s;ring
  rcases e with rfl|rfl
  ·
    change s*(exp ((1-1)*(-x))+exp ((1-1)*(-x))+exp ((1-1)*(-x))+exp ((1-1)*(-x))) +
      t*(cosh x)⁻¹*(exp ((2-1)*x)+exp ((0-1)*x)) = 2
    norm_num; linarith
  · change s*(exp ((1-1)*(-x))+exp ((1-1)*(-x))+exp ((1-1)*(-x))+exp ((1-1)*(-x))) +
      t*(cosh x)⁻¹*(exp ((0-1)*x)+exp ((2-1)*x)) = 2
    norm_num; linarith
lemma matchLoss {y : Row} {x : ℝ} (hx : 0 < x) (hc : Candidate 5 y) (hn : ¬ Pure 5 y) :
    H x 2 (mr x) y < 2*t*log (cosh x)-3*t/8*tanh x^2 := by
  obtain ⟨a,b,c⟩ := regular hc hn
  obtain ⟨fe,pr⟩ := cand_ok hc
  rw [price5,cost6] at pr
  let R := t*(y 4-1+(y 5-1))
  have R0 : 0 ≤ R := mul_nonneg tp.le (by linarith [(b 4 (by decide)).1,(b 5 (by decide)).1])
  have R1 : R ≤ 5*t/6 := by
    unfold R; linarith only [mul_le_mul_of_nonneg_left c tp.le]
  have E : s*((1-y 0)+(1-y 1)+(1-y 2)+(1-y 3))=R := by
    unfold R; linarith only [pr,show 4*s+2*t=2 by unfold s;ring]
  have p (i : Fin 6) (g : i.val < 4) :=
    secant (sub_nonneg.mpr (fe.1 i g).2) (show 1-y i ≤ 3/4 by linarith [a i g]) (-x)
  have q (i : Fin 6) (g : 4 ≤ i.val) :=
    secant (sub_nonneg.mpr (b i g).1) (show y i-1 ≤ 3/4 by linarith [(b i g).2]) x
  have U := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (p 0 (by decide)) (p 1 (by decide))) (p 2 (by decide))) (p 3 (by decide))) sp.le
  have V := mul_le_mul_of_nonneg_left (add_le_add (q 4 (by decide)) (q 5 (by decide)))
    (mul_nonneg tp.le (inv_pos.mpr (cosh_pos x)).le)
  rw [show (3:ℝ)/4 * -x = -(3/4)*x by ring] at U
  rw [matchForm]
  have g : 3*t/8*tanh x ^ 2 < 2-chiM x y := by
    apply matching_drop hx R0 R1
    rw [matchChi]
    linarith only [U,V,congrArg (fun z => z*(exp (-(3/4)*x)-1)) E,
      show R=t*(y 4-1+(y 5-1)) from rfl,
      congrArg (fun z => z*(cosh x)⁻¹*(exp (3/4*x)-1)) (show R=t*(y 4-1+(y 5-1)) from rfl)]
  linarith only [g]
lemma matchMixed {m : ℕ} [NeZero m] (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x) {Y : Rows m}
    (hc : ∀ j, Candidate 5 (row Y j)) (hn : ¬InFamily 5 Y) :
    N Y (level 5) x < best m x := by
  rw [price5]
  unfold InFamily at hn
  obtain ⟨j,hj⟩ := not_forall.mp hn
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  refine drop_sum ?_ ⟨j,matchLoss hx (hc j) hj⟩ (matchPen hm x)
  intro i
  by_cases e : Pure 5 (row Y i)
  · exact (matchPure e _).le
  exact (matchLoss hx (hc i) e).le.trans (sub_le_self _ (by have := tp; positivity))
end Square
