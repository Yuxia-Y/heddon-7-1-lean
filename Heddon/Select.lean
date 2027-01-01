import Heddon.Hull
import Heddon.FullMiddle
open Real Finset
noncomputable section
namespace Square
def Cut (c : ℝ) (y : Row) : Prop :=
  (∃ i, level (key i) = c ∧ y = pt i) ∨
  ∃ i j, level (key i) < c ∧ c < level (key j) ∧ y = cross i j c
lemma exact_cut {k : K} {y : Row} : Cut (level k) y ↔ Candidate k y := by
  simp only [Cut,Candidate,level_inc.lt_iff_lt,level_inc.injective.eq_iff]
lemma top (u : Row) (fe : Feasible u) (n : Fin 6) : u n ≤ pt 14 n := by
  rw [showV]
  change u n ≤ six 1 1 1 1 2 2 n
  have g := range2 fe n
  have h := fe.1
  fin_cases n <;> norm_num [six] at g ⊢ <;> first | exact g | exact (h _ (by decide)).2
lemma costTop {u : Row} (fe : Feasible u) : cost u ≤ level 6 := by
  have e : level 6 = cost (pt 14) := rfl
  rw [e]; apply sum_le_sum
  exact fun i _ => mul_le_mul_of_nonneg_left (top u fe i) (wp i).le
lemma costZero {u : Row} (fe : Feasible u) : level 0 ≤ cost u := by
  rw [show level 0 = 0 by rw [level_eval];rfl]
  exact sum_nonneg fun i _ => mul_nonneg (wp i).le (bounds_of_faces fe i).1
lemma sandwich {a b c A B M : ℝ} (lo : a < c) (hi : c < b)
    (h : (1-(c-a)/(b-a))*A+((c-a)/(b-a))*B < M) :
    (B-M)/(b-c) < (A-M)/(a-c) := by
  have hb := sub_pos.mpr (lo.trans hi)
  have hc := sub_pos.mpr hi
  rw [lt_div_iff_of_neg (sub_neg.mpr lo), div_mul_eq_mul_div,lt_div_iff₀ hc]
  field_simp at h
  linarith
/-- A supporting functional of a price section is maximized at a listed point.
The dual price is nonnegative because the top vertex dominates every row. -/
theorem choose_row {y : Row} {c : ℝ} (fe : Feasible y) (le : cost y ≤ c)
    (cap : c ≤ level 6) (f : Row) (hp : ∀ i, 0 ≤ f i) :
    ∃ v, Cut c v ∧ lin f y ≤ lin f v := by
  by_contra! h
  have tmax : lin f y ≤ lin f (pt 14) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (top y fe i) (hp i)
  have strict : c < level 6 := lt_of_le_of_ne cap fun e =>
    (h _ (Or.inl ⟨14,e.symm,rfl⟩)).not_ge tmax
  let p (i : V) := level (key i)
  let b (i : V) := (lin f (pt i)-lin f y)/(p i-c)
  let upper := univ.filter (fun i => c < p i)
  have ht : (14 : V) ∈ upper := mem_filter.mpr ⟨mem_univ _,strict⟩
  obtain ⟨j,hj,high⟩ := exists_max_image upper b ⟨14,ht⟩
  have jh := (mem_filter.mp hj).2
  have pos : 0 ≤ b j :=
    (div_nonneg (sub_nonneg.mpr tmax) (sub_nonneg.mpr strict.le)).trans (high 14 ht)
  let lower := univ.filter fun i => p i < c
  obtain ⟨r,rj,rl⟩ : ∃ r, b j < r ∧ ∀ i, p i < c → r < b i := by
    by_cases s : lower.Nonempty
    · obtain ⟨i,hi,low⟩ := exists_min_image lower b s
      have ih := (mem_filter.mp hi).2
      have g := h (cross i j c) (Or.inr ⟨i,j,ih,jh,rfl⟩)
      unfold cross at g; rw [linmix] at g
      have d : b j < b i := sandwich ih jh g
      obtain ⟨r,r1,r2⟩ := exists_between d
      exact ⟨r,r1,fun n hn => r2.trans_le (low n (mem_filter.mpr ⟨mem_univ _,hn⟩))⟩
    obtain ⟨r,g⟩ := exists_gt (b j)
    exact ⟨r,g,fun i hi => (s ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim⟩
  let F : Row := fun n => f n-r*w n
  have idn (u : Row) : lin F u = lin f u-r*cost u := by
    unfold lin F cost; simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  obtain ⟨i,_,hm⟩ := exists_max_image (univ : Finset V) (fun i => lin F (pt i)) univ_nonempty
  have m := hull fe F (lin F (pt i)) (fun n => hm n (mem_univ n))
  rw [idn,idn,key_cost] at m
  change lin f y - r*cost y ≤ lin f (pt i)-r*p i at m
  have e : r*(p i-c) ≤ lin f (pt i)-lin f y := by
    linarith only [m,mul_le_mul_of_nonneg_left le (pos.trans rj.le)]
  rcases lt_trichotomy (p i) c with l|l|l
  · exact (lt_div_iff_of_neg (sub_neg.mpr l) |>.mp (rl i l)).not_ge e
  · rw [l,sub_self,mul_zero] at e
    exact (h _ (Or.inl ⟨i,l,rfl⟩)).not_ge (sub_nonneg.mp e)
  have g := (high i (mem_filter.mpr ⟨mem_univ _,l⟩)).trans_lt rj
  exact ((div_lt_iff₀ (sub_pos.mpr l)).mp g).not_ge e
end Square
