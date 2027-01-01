import Heddon.GlobalResult

/-!
# Theorem for the real face relaxation of the unit square

C. Heddon, "Exact Direct-Sum Defects of the Planar Cut-Rank Integral on the Unit Square",
Hexagon 2612.02431v1, equations (1.2)–(1.4), (1.6)–(1.10), Conjecture 7.1.
Coordinates are indexed first, then rows. The main results are
`Square.heddon_7_1` and `Square.heddon_equality` at the end of this file.
-/
open Real Finset
noncomputable section
namespace Square
variable {m : ℕ}

/-- The four triangle constraints and singleton budget in (1.10). -/
def Face (L : ℝ) (u : Row) : Prop :=
  (∀ i : Fin 6, i.val < 4 → 0 ≤ u i ∧ u i ≤ L) ∧
  (|u 0-u 1| ≤ u 4 ∧ u 4 ≤ u 0+u 1) ∧
  (|u 1-u 2| ≤ u 5 ∧ u 5 ≤ u 1+u 2) ∧
  (|u 2-u 3| ≤ u 4 ∧ u 4 ≤ u 2+u 3) ∧
  (|u 3-u 0| ≤ u 5 ∧ u 5 ≤ u 3+u 0)
def Domain (m : ℕ) (d : ℝ) : Set (Rows m) :=
  {X | ∀ j, Face (log d) (fun i => X i j)}
/-- (1.3), equivalently the weighted sum by cost6 in Faces. -/
def C (u : Row) := s*(u 0+u 1+u 2+u 3)+t*(u 4+u 5)
/-- The score of (1.4). A finite nonempty set of inputs has a largest score. -/
def Gm (X : Rows m) : ℝ :=
  C (fun i => log (∑ j, exp (X i j))) - sSup (Set.range fun j => C (fun i => X i j))
/-- Equations (1.6)–(1.9). Division and subtraction inside Jm are real. -/
def Jm (m : ℕ) (D : ℝ) (q : ℕ) :=
  log (1+(q:ℝ)*((m:ℝ)-q)/(m:ℝ)^2*((D-1)^2/D))
def PhiMatch (d : ℝ) (m : ℕ) := t * Jm m (d^2) (m/2)
def PhiSide (d : ℝ) (m : ℕ) :=
  if m%4=2 then s*Jm m d (m/2-1)+(1-s)*Jm m d (m/2)
  else Jm m d (m/2)
def answer (m : ℕ) (d : ℝ) := 2*log (m:ℝ)+max (PhiMatch d m) (PhiSide d m)
def dilate (L : ℝ) (Y : Rows m) : Rows m := fun i j => L*Y i j
def normal (L : ℝ) (X : Rows m) : Rows m := fun i j => X i j/L

lemma Jm_trans (m q : ℕ) (x : ℝ) : Jm m (exp (2*x)) q = J (coeff m q) x := by
  rw [J_original]; unfold Jm coeff; congr 1; ring
lemma families_trans (m : ℕ) {d : ℝ} (hd : 1 < d) :
    PhiMatch d m = M (αm m) (log d) ∧ PhiSide d m = S (αm m) (βm m) (log d) := by
  have h : 0 < d := by linarith
  have e (q : ℕ) : Jm m d q = J (coeff m q) (log d/2) := by
    simpa only [show 2*(log d/2)=log d by ring,exp_log h] using Jm_trans m q (log d/2)
  have g := Jm_trans m (m/2) (log d)
  rw [two_mul,exp_add,exp_log h,←sq] at g
  constructor
  · rw [PhiMatch,g]; rfl
  unfold PhiSide S βm αm; split <;> simp only [e]; ring
lemma answer_trans (m : ℕ) {d : ℝ} (hd : 1 < d) :
    answer m d = 2*log (m:ℝ)+best m (log d) := by
  rw [answer,(families_trans m hd).1,(families_trans m hd).2]; rfl
lemma face_scale {L : ℝ} (h : 0 < L) (u : Row) :
    Face L (fun i => L*u i) ↔ Feasible u := by
  have q (x : ℝ) : L*x ≤ L ↔ x ≤ 1 := by
    simpa using (mul_le_mul_iff_right₀ h : L*x ≤ L*1 ↔ x ≤ 1)
  have r (x : ℝ) : 0 ≤ L*x ↔ 0 ≤ x := by
    simpa using (mul_le_mul_iff_right₀ h : L*0 ≤ L*x ↔ 0 ≤ x)
  simp only [Face,Feasible,triangle,← mul_sub,← mul_add,abs_mul,abs_of_pos h,
    mul_le_mul_iff_right₀ h,q,r]
lemma domain_scale {d : ℝ} (hd : 1 < d) (Y : Rows m) :
    dilate (log d) Y ∈ Domain m d ↔ Valid Y :=
  forall_congr' fun j => face_scale (log_pos hd) (row Y j)
lemma scale_normal {L : ℝ} (h : 0 < L) (X : Rows m) :
    dilate L (normal L X) = X := by
  funext i j; exact mul_div_cancel₀ _ h.ne'
lemma scale_C (L : ℝ) (Y : Rows m) (j : Fin m) :
    C (fun i => dilate L Y i j) = cost (row Y j)*L := by
  rw [cost6];unfold C dilate row;ring
lemma scale_G [NeZero m] {L : ℝ} (h : 0 < L) (Y : Rows m) :
    Gm (dilate L Y) = 2*log (m:ℝ)+N Y (peak Y) L := by
  have hg : IsGreatest (Set.range fun j => C (fun i => dilate L Y i j)) (peak Y*L) := by
    obtain ⟨j,e⟩ := peak_at Y
    refine ⟨⟨j,by dsimp only;rw [scale_C,e]⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    dsimp only;rw [scale_C];exact mul_le_mul_of_nonneg_right (peak_le _ _) h.le
  rw [Gm,hg.csSup_eq]
  change C (fun i => log (Z fun j => L*Y i j)) - _ = _
  rw [N,agg,cost6]; unfold C logMean s
  ring

/-- Real dimension cap version of Heddon 7.1. IsGreatest includes attainment. -/
theorem heddon_7_1 (m : ℕ) (d : ℝ) (hm : 3 ≤ m) (hd : 1 < d) :
    IsGreatest (Gm '' Domain m d) (answer m d) := by
  letI : NeZero m := ⟨by omega⟩
  have hx := log_pos hd
  obtain ⟨Y,w⟩ := attained hm (log d)
  obtain ⟨fy,ey⟩ := realized hm hx w
  rw [answer_trans m hd]
  refine ⟨⟨dilate (log d) Y,(domain_scale hd Y).mpr fy,by rw [scale_G hx,ey]⟩,?_⟩
  rintro _ ⟨X,f,rfl⟩
  let U := normal (log d) X
  have e : dilate (log d) U = X := scale_normal hx X
  have hu : Valid U := (domain_scale hd U).mp (e.symm ▸ f)
  rw [←e,scale_G hx]
  exact add_le_add_left (normalized_sharp hm hx hu).1 _

/-- Complete classification of maximizing six-coordinate profiles.
The two alternatives are pure, even at a tie. -/
theorem heddon_equality (m : ℕ) (d : ℝ) (hm : 3 ≤ m) (hd : 1 < d) (X : Rows m) :
    (X ∈ Domain m d ∧ Gm X = answer m d) ↔
    ((∃ a, X=dilate (log d) (pairs a) ∧ Balanced m (cnt a) ∧ PhiSide d m ≤ PhiMatch d m) ∨
     (∃ a b, X=dilate (log d) (edges a b) ∧
        OptimalSide m (cnt a) (cnt b) (cnt (diffB a b)) ∧ PhiMatch d m ≤ PhiSide d m)) := by
  letI : NeZero m := ⟨by omega⟩
  have hx := log_pos hd
  rw [answer_trans m hd,(families_trans m hd).1,(families_trans m hd).2]
  constructor
  · rintro ⟨f,g⟩
    let Y := normal (log d) X
    have e : dilate (log d) Y = X := scale_normal hx X
    have h : Valid Y := (domain_scale hd Y).mp (e.symm ▸ f)
    rw [← e,scale_G hx,add_right_inj] at g
    rcases (normalized_sharp hm hx h).2.mp g with ⟨a,r,t',k⟩|⟨a,b,r,t',k⟩
    · exact Or.inl ⟨a,by rw [←e,r],t',(le_max_right _ _).trans_eq k.symm⟩
    exact Or.inr ⟨a,b,by rw [←e,r],t',(le_max_left _ _).trans_eq k.symm⟩
  have good {Y : Rows m} (r : X=dilate (log d) Y) (w : Won Y (log d)) :
      X ∈ Domain m d ∧ Gm X = 2*log (m:ℝ)+best m (log d) := by
    obtain ⟨fy,ey⟩ := realized hm hx w
    rw [r,domain_scale hd,scale_G hx,ey];exact ⟨fy,rfl⟩
  rintro (⟨a,r,t',k⟩|⟨a,b,r,t',k⟩)
  · exact good r (Or.inl ⟨a,rfl,t',(max_eq_left k).symm⟩)
  exact good r (Or.inr ⟨a,b,rfl,t',(max_eq_right k).symm⟩)
end Square
end
#print axioms Square.heddon_7_1
#print axioms Square.heddon_equality
