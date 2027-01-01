import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/- Heddon/Base.lean -/
section
/-! Real analysis and directed rounding for the unit-square theorem. -/
namespace Replay
def D : Nat := 100000000000000
def up (n d : Nat) := (n+d-1)/d
def bits (k : Nat) (n : Nat) : Nat := match k with
  | 0 => n
  | m+1 => let r := bits m n; up (r*r) D
/-- a and b represent nonnegative numbers in units of 1/D.
Use exp((a-b)/D) ≤ (1-(a-b)/(D*2^18))^(-2^18). -/
def expo (a b : Nat) : Nat :=
  let n := 262144
  bits 18 (up (D*D*n) (D*n+b-a))
end Replay
/- ===== Rounding ===== -/
/-! Real soundness of the directed integer exponential upper bound used by Replay. -/
open Real
namespace Replay

lemma Dpos : (0:ℝ) < D := by norm_num [D]

lemma up_correct (n d : ℕ) (hd : 0 < d) : n ≤ up n d * d := by
  let x := n + d - 1
  have h := Nat.mod_lt x hd
  have e := Nat.mod_add_div x d
  change n ≤ x / d * d
  rw [Nat.mul_comm]
  omega

lemma bits_step (k n : ℕ) :
    ((bits k n : ℝ) / D)^2 ≤ (bits (k+1) n : ℝ)/D := by
  have hp := Dpos
  have h : (bits k n : ℝ) * bits k n ≤ (up (bits k n * bits k n) D : ℝ) * D := by
    exact_mod_cast up_correct (bits k n * bits k n) D (by decide)
  rw [bits]
  field_simp
  linarith

lemma bits_correct {x : ℝ} (n : ℕ) (h : exp x ≤ (n:ℝ)/D) (k : ℕ) :
    exp ((2:ℝ)^k * x) ≤ (bits k n : ℝ)/D := by
  induction k with
  | zero => simp only [pow_zero,one_mul,bits]; exact h
  | succ k ih =>
    rw [pow_succ, mul_right_comm, mul_two, exp_add, ← sq]
    exact (pow_le_pow_left₀ (exp_pos _).le ih 2).trans (bits_step k n)

theorem expo_correct (a b : ℕ) (hd : a < D*262144+b) {x : ℝ}
    (hx : x ≤ ((a:ℝ)-b)/D) : exp x ≤ (expo a b : ℝ)/D := by
  let d := D*262144+b-a
  let n := up (D*D*262144) d
  have dp : 0 < d := Nat.sub_pos_of_lt hd
  have dp' : 0 < (d:ℝ) := by exact_mod_cast dp
  have de : (d:ℝ) = (D:ℝ)*262144 + b - a := by
    unfold d
    rw [Nat.cast_sub hd.le]; push_cast; rfl
  have hD := Dpos
  let u := (((a:ℝ)-b)/D)/262144
  have h : 0 < 1-u := by
    unfold u
    rw [sub_pos,div_lt_iff₀ (by norm_num),div_lt_iff₀ hD]
    linarith
  have h1 : exp u ≤ 1/(1-u) := by
    rw [le_div_iff₀ h]
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (exp_pos u).le
    rw [← exp_add, add_neg_cancel,exp_zero] at e
    linarith
  have h2 : 1/(1-u) ≤ (n:ℝ)/D := by
    have e : (D:ℝ)*D*262144 ≤ (n:ℝ)*d := by
      exact_mod_cast up_correct (D*D*262144) d dp
    rw [de] at e
    rw [div_le_div_iff₀ h hD]
    unfold u
    field_simp
    linarith
  have e := bits_correct n (h1.trans h2) 18
  have eq : (2:ℝ)^18 * u = ((a:ℝ)-b)/D := by unfold u; ring
  rw [eq] at e
  exact (Real.exp_le_exp.mpr hx).trans e

end Replay

/- ===== Lower ===== -/
/-! Bounds for the two competing families. All logarithms are natural. -/
noncomputable section
open Real Set
namespace Square
def t : ℝ := √2 - 1
def s : ℝ := (1 - t) / 2
def g : ℝ := 16 * t / 9
theorem t_bounds : 0.4142 < t ∧ t < 0.42 := by
  unfold t
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
theorem tp : 0 < t := by linarith [t_bounds.1]
theorem sp : 0 < s := by unfold s; linarith [t_bounds.2]
theorem gmin : 0.736 < g := by unfold g; linarith [t_bounds.1]

lemma increase {f f' : ℝ → ℝ} {a : ℝ} (h : ∀ x, HasDerivAt f (f' x) x)
    (h' : ∀ x, a ≤ x → 0 ≤ f' x) {x : ℝ} (hx : a ≤ x) : f a ≤ f x := by
  have m : MonotoneOn f (Ici a) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici a)
      (fun z _ => (h z).continuousAt.continuousWithinAt)
      (fun z _ => (h z).hasDerivWithinAt)
      (fun z hz => h' z (interior_subset hz))
  exact m (left_mem_Ici) hx hx

lemma td (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (cosh_pos x).ne'
  have he : tanh = fun z => sinh z / cosh z := funext tanh_eq_sinh_div_cosh
  rw [he]
  convert h using 1
  field_simp [(cosh_pos x).ne']

lemma ld (x : ℝ) : HasDerivAt (fun y => log (cosh y)) (tanh x) x := by
  rw [tanh_eq_sinh_div_cosh]
  exact (Real.hasDerivAt_cosh x).log (cosh_pos x).ne'

lemma t0 : tanh 0 = 0 := by simp [tanh_eq_sinh_div_cosh]

lemma tupper {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  have h := increase (f := fun z => z - tanh z) (f' := fun z => 1 - (1 - tanh z ^ 2))
    (fun z => (hasDerivAt_id' z).sub (td z)) (fun z _ => by nlinarith [sq_nonneg (tanh z)]) hx
  simpa [t0, sub_nonneg] using h

lemma tlower {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ tanh x := by
  have h := increase (f := fun z => tanh z - z + z ^ 3 / 3)
      (f' := fun z => (1 - tanh z ^ 2) - 1 + (↑(3:ℕ) * z ^ (3-1:ℕ)) / 3)
      (fun z => ((td z).sub (hasDerivAt_id' z)).add ((hasDerivAt_pow 3 z).div_const 3))
      (fun z hz => by
        have ht : 0 ≤ tanh z := by
          rw [tanh_eq_sinh_div_cosh]
          exact div_nonneg (sinh_nonneg_iff.mpr hz) (cosh_pos z).le
        norm_num
        nlinarith [tupper hz]) hx
  simp at h
  linarith

lemma logcosh_lower {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 - x ^ 4 / 12 ≤ log (cosh x) := by
  have h := increase (f := fun z => log (cosh z) - z ^ 2 / 2 + z ^ 4 / 12)
    (f' := fun z => tanh z - (↑(2:ℕ) * z ^ (2-1:ℕ)) / 2 + (↑(4:ℕ) * z ^ (4-1:ℕ)) / 12)
    (fun z => ((ld z).sub ((hasDerivAt_pow 2 z).div_const 2)).add
      ((hasDerivAt_pow 4 z).div_const 12))
    (fun z hz => by norm_num; linarith [tlower hz]) hx
  simp at h
  linarith

lemma logcosh_tangent {x a : ℝ} (hx : a ≤ x) :
    log (cosh a) + tanh a * (x - a) ≤ log (cosh x) := by
  have mono : Monotone tanh := monotone_of_hasDerivAt_nonneg td (fun z => by
    change 0 ≤ 1 - tanh z ^ 2
    rw [tanh_eq_sinh_div_cosh, div_pow, sub_nonneg, div_le_iff₀ (by positivity : 0 < cosh z ^ 2)]
    linarith [cosh_sq_sub_sinh_sq z])
  have h := increase (f := fun z => log (cosh z) - tanh a * z)
      (f' := fun z => tanh z - tanh a * 1)
      (fun z => (ld z).sub ((hasDerivAt_id' z).const_mul (tanh a)))
      (fun z hz => by linarith [mono hz]) hx
  linarith

lemma pow_le_exp (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    (1 + x / n)^n ≤ exp x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ exp (x/n) ^ n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x/n)]) n
    _ = exp x := by rw [← Real.exp_nat_mul]; congr 1; field_simp

lemma tanh_one : 3/4 < tanh 1 := by
  have h1 : 8/3 < exp 1 := lt_of_lt_of_le (by norm_num) (pow_le_exp 1 (by norm_num) 32 (by norm_num))
  have h2 : 7 / exp 1 < exp 1 := by
    rw [div_lt_iff₀ (exp_pos _)]
    nlinarith
  rw [tanh_eq_sinh_div_cosh, lt_div_iff₀ (cosh_pos _), sinh_eq, cosh_eq, Real.exp_neg]
  rw [div_eq_mul_inv] at h2
  linarith

/-- J(d²,h) in the coordinate L = log d, with α = h(m-h)/m². -/
def J (α x : ℝ) : ℝ := log (1 + 4 * α * sinh x ^ 2)
def M (α x : ℝ) : ℝ := t * J α x
def S (α β x : ℝ) : ℝ := s * J β (x/2) + (1-s) * J α (x/2)

lemma matching_lower {α : ℝ} (ha : 2/9 ≤ α) (x : ℝ) : g * log (cosh x) ≤ M α x := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Ioi 0 by norm_num) (show cosh x ^ 2 ∈ Ioi 0 from by
      exact pow_pos (cosh_pos _) _)
    (show (0:ℝ) ≤ 1/9 by norm_num) (show (0:ℝ) ≤ 8/9 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, log_one, log_pow] at h
  have hle : 1/9 * 1 + 8/9 * cosh x ^ 2 ≤ 1 + 4 * α * sinh x ^ 2 := by
    nlinarith [cosh_sq_sub_sinh_sq x, mul_le_mul_of_nonneg_right ha (sq_nonneg (sinh x))]
  have h' := h.trans (Real.log_le_log (by positivity) hle)
  unfold M J g
  convert mul_le_mul_of_nonneg_left h' tp.le using 1
  norm_num
  ring
end Square
end

/- ===== Score ===== -/
noncomputable section
open Real Set Finset
namespace Square
variable {m : ℕ} [NeZero m]
def Z (f : Fin m → ℝ) := ∑ j, exp (f j)
def logMean (f : Fin m → ℝ) := log (Z f) - log (m:ℝ)

lemma Zpos (f : Fin m → ℝ) : 0 < Z f :=
  Finset.sum_pos (fun j _ => exp_pos (f j)) Finset.univ_nonempty

lemma normalized (f : Fin m → ℝ) : (∑ j, exp (f j - log (Z f))) = 1 := by
  simp only [exp_sub, exp_log (Zpos f), div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (Zpos f).ne'

lemma logMean_combo (f h : Fin m → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b=1) :
    logMean (fun j => a*f j + b*h j) ≤ a*logMean f + b*logMean h := by
  let k := fun j => a*f j + b*h j
  let r := a*log (Z f) + b*log (Z h)
  have L : (∑ j, exp (k j - r)) ≤ 1 := by
    calc
      _ ≤ ∑ j, (a*exp (f j - log (Z f)) + b*exp (h j - log (Z h))) := by
        apply Finset.sum_le_sum
        intro j _
        have hc := convexOn_exp.2 (mem_univ (f j - log (Z f))) (mem_univ (h j - log (Z h))) ha hb one
        simp only [smul_eq_mul] at hc
        unfold k r
        convert hc using 2
        ring
      _ = 1 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, normalized, normalized]; linarith
  have hZ : Z k ≤ exp r := by
    simp only [exp_sub, div_eq_mul_inv, ← sum_mul] at L
    rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at L
    exact L
  have hh := (log_le_iff_le_exp (Zpos k)).mpr hZ
  unfold r at hh
  change logMean k ≤ _
  unfold logMean
  linarith [congrArg (fun z : ℝ => z * log (m:ℝ)) one]

lemma logMean_tail (f : Fin m → ℝ) {a b v : ℝ} (hab : a ≤ b) (cap : ∀ j, f j ≤ v) :
    logMean (fun j => b * f j) ≤ logMean (fun j => a * f j) + (b-a)*v := by
  have hZ : Z (fun j => b*f j) ≤ Z (fun j => a*f j) * exp ((b-a)*v) := by
    unfold Z
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [← exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (cap j) (sub_nonneg.mpr hab)]
  have hh := log_le_log (Zpos _) hZ
  rw [log_mul (Zpos _).ne' (exp_pos _).ne', log_exp] at hh
  unfold logMean
  linarith

def w (i : Fin 6) := if i.val < 4 then s else t
lemma wp (i : Fin 6) : 0 < w i := by unfold w; split; exact sp; exact tp
abbrev Rows (m : ℕ) := Fin 6 → Fin m → ℝ
def cost (u : Fin 6 → ℝ) : ℝ := ∑ i, w i * u i
def agg (Y : Rows m) := cost (fun i => logMean (Y i))
/-- Adjusted defect on a fixed common-price section. Columns indexed first. -/
def N (Y : Rows m) (c x : ℝ) := agg (fun i j => x * Y i j) - c*x

lemma agg_combo (U V : Rows m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b=1) :
    agg (fun i j => a*U i j + b*V i j) ≤ a*agg U + b*agg V := by
  unfold agg cost
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact le_trans (mul_le_mul_of_nonneg_left (logMean_combo (U i) (V i) ha hb one) (wp i).le)
    (le_of_eq (by ring))

theorem N_convex (Y : Rows m) (c : ℝ) : ConvexOn ℝ univ (N Y c) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb one
  simp only [smul_eq_mul,N]
  have h := agg_combo (fun i j => x*Y i j) (fun i j => y*Y i j) ha hb one
  simp only [add_mul, mul_assoc] at *
  linarith

/-- Affine motion across two price sections preserves strict exclusion if one
endpoint is strictly suboptimal and both coefficients are positive. -/
theorem exclude_gap (U V : Rows m) {a b c d x B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (one : a+b=1) (lo : N U c x ≤ B) (hi : N V d x ≤ B)
    (strict : N U c x < B ∨ N V d x < B) :
    N (fun i j => a*U i j+b*V i j) (a*c+b*d) x < B := by
  have h := agg_combo (fun i j => x*U i j) (fun i j => x*V i j) ha.le hb.le one
  have idn : (fun i j => x * (a*U i j + b*V i j)) =
     (fun i j => a*(x*U i j) + b*(x*V i j)) := by funext i j; ring
  have H : N (fun i j => a*U i j+b*V i j) (a*c+b*d) x ≤ a*N U c x + b*N V d x := by
    unfold N; rw [idn]; linarith
  refine H.trans_lt ?_
  rcases strict with h1|h2
  · linarith [mul_lt_mul_of_pos_left h1 ha, mul_le_mul_of_nonneg_left hi hb.le,
      congrArg (fun r => r * B) one]
  · linarith [mul_lt_mul_of_pos_left h2 hb, mul_le_mul_of_nonneg_left lo ha.le,
      congrArg (fun r => r * B) one]

def cap (c : ℝ) (i : Fin 6) := if i.val < 4 then (1 : ℝ) else c
theorem N_tail (Y : Rows m) {c a b : ℝ} (hc : 1 ≤ c) (hab : a ≤ b)
    (hcap : ∀ i j, Y i j ≤ cap c i) :
    N Y c b ≤ N Y c a + (b-a) := by
  have hcst : cost (cap c) - c ≤ 1 := by
    unfold cost
    simp [Fin.sum_univ_succ, w, cap]
    unfold s
    nlinarith [t_bounds.2]
  have h : agg (fun i j => b * Y i j) ≤ agg (fun i j => a * Y i j) + (b-a)*cost (cap c) := by
    unfold agg cost
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (logMean_tail (Y i) hab (hcap i)) (wp i).le).trans
      (le_of_eq (by ring))
  unfold N
  linarith [mul_le_mul_of_nonneg_left hcst (sub_nonneg.mpr hab)]

end Square
end

/- ===== Taylor ===== -/
noncomputable section
open Real Set Finset
namespace Square
variable {m : ℕ} [NeZero m]

lemma mp (m : ℕ) [NeZero m] : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)

lemma mean_tangent (f : Fin m → ℝ) (r : ℝ) :
    (m:ℝ) * logMean f ≤ ∑ j, (r + exp (f j - r) - 1) := by
  have mh := mp m
  have hp : 0 < (Z f * exp (-r)) / (m : ℝ) := div_pos (mul_pos (Zpos _) (exp_pos _)) mh
  have h := Real.log_le_sub_one_of_pos hp
  rw [log_div (mul_pos (Zpos _) (exp_pos _)).ne' mh.ne',
      log_mul (Zpos _).ne' (exp_pos _).ne', log_exp] at h
  have hh := (le_div_iff₀ mh).mp (show log (Z f) + -r - log (m:ℝ) + 1 ≤
    Z f * exp (-r) / (m:ℝ) by linarith)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_eq_add_neg (f _) r, Real.exp_add, ← sum_mul, logMean]
  unfold Z at hh ⊢
  linarith

def H (x c : ℝ) (r y : Fin 6 → ℝ) :=
  cost (fun i => r i + exp (x * y i - r i) - 1) - c*x

/-- The actual averaged column objective is bounded by the sum of row tangents. -/
theorem tangent (Y : Rows m) (c x : ℝ) (r : Fin 6 → ℝ) :
    (m:ℝ) * N Y c x ≤ ∑ j, H x c r (fun i => Y i j) := by
  unfold N agg H cost
  rw [mul_sub, mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_comm]
  apply sub_le_sub_right
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (mean_tangent _ _) (wp i).le

lemma taylor_bound {x : ℝ} (h : |x| ≤ 1) :
    exp x ≤ 1 + x + x^2/2 + x^3/6 + x^4/12 := by
  have M := (abs_le.mp (Real.exp_bound h (show 0 < 4 by decide))).2
  rw [(show Even 4 from ⟨2,rfl⟩).pow_abs x] at M
  norm_num [sum_range_succ, Nat.factorial] at M
  linarith [show (0:ℝ) ≤ x^4 by positivity]

def centered (c : ℝ) (y : Fin 6 → ℝ) (i : Fin 6) := y i - c/2
def mom (n : ℕ) (c : ℝ) (y : Fin 6 → ℝ) :=
  cost (fun i => centered c y i ^ n)
def bound (c : ℝ) (y : Fin 6 → ℝ) :=
  mom 2 c y/2 + 0.7 * max (mom 3 c y) 0 / 6 + 0.98*mom 4 c y/24

lemma mass : ∑ i, w i = 2 := by
  simp [Fin.sum_univ_succ,w]; unfold s; ring

lemma row_taylor {x c : ℝ} {y : Fin 6 → ℝ} (hprice : cost y = c)
    (hc : ∀ i, |centered c y i| ≤ 1) (hx : 0 < x) (hu : x ≤ 0.7) (hb : bound c y ≤ 1/3) :
    H x c (fun _ => x*c/2) y ≤ x^2/3 := by
  let z := centered c y
  have lin : cost z = 0 := by
    unfold cost at *
    simp only [z, centered, mul_sub, sum_sub_distrib, ← sum_mul, mass]
    linarith
  have p : 0 ≤ mom 4 c y := by
    unfold mom cost
    apply sum_nonneg; intro i _; exact mul_nonneg (wp i).le (by positivity)
  have h : H x c (fun _ => x*c/2) y ≤
      x^2 * (mom 2 c y/2 + x * mom 3 c y / 6 + x^2 * mom 4 c y/12) := by
    let P := fun i => x*c/2 + x*z i + x^2/2*(z i)^2 +
      x^3/6*(z i)^3 + x^4/12*(z i)^4
    have le : H x c (fun _ => x*c/2) y ≤ cost P - c*x := by
      unfold H cost
      refine sub_le_sub_right (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (wp i).le) _
      have harg : |x * z i| ≤ 1 := by
        rw [abs_mul,abs_of_pos hx]
        exact (mul_le_mul_of_nonneg_left (hc i) hx.le).trans (by linarith)
      have hi := taylor_bound harg
      have eq : x * y i - x*c/2 = x * z i := by unfold z centered; ring
      simp only [eq,P]
      linarith
    refine le.trans (le_of_eq ?_)
    have e : cost P = x*c/2 * (∑ i, w i) + x * cost z +
        x^2/2*mom 2 c y + x^3/6*mom 3 c y + x^4/12*mom 4 c y := by
      unfold mom cost
      simp only [P, z, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intros
      ring
    rw [e, lin, mass]
    ring
  have k : x * mom 3 c y ≤ 0.7 * max (mom 3 c y) 0 := by
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hx.le).trans
      (mul_le_mul_of_nonneg_right hu (le_max_right _ _))
  have k' := mul_le_mul_of_nonneg_right (show x^2 ≤ 0.49 by nlinarith) p
  unfold bound at hb
  refine h.trans ?_
  rw [div_eq_mul_one_div (x^2) 3]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

lemma small (Y : Rows m) {c : ℝ}
    (hprice : ∀ j, cost (fun i => Y i j) = c)
    (hc : ∀ j i, |centered c (fun k => Y k j) i| ≤ 1)
    (hb : ∀ j, bound c (fun i => Y i j) ≤ 1/3)
    (x : ℝ) (hx : 0 < x) (hu : x ≤ 0.7) : N Y c x ≤ x^2/3 := by
  apply (mul_le_mul_iff_right₀ (mp m)).mp
  refine (tangent Y c x (fun _ => x*c/2)).trans ?_
  have eq : (m:ℝ) * (x^2/3) = ∑ _ : Fin m, x^2/3 := by simp
  rw [eq]
  exact sum_le_sum fun j _ => row_taylor (hprice j) (hc j) hx hu (hb j)

end Square
end

/- ===== Envelope ===== -/
noncomputable section
open Real Set
namespace Square
/-- Three exact lower bounds on exp which suffice for the large-L comparison. -/
lemma log_bounds :
    -1.51 < log (2/9) ∧ -1.44 < log (6/25) ∧ -1.40 < log (1/4) := by
  have a : 9/2 < exp 1.51 := lt_of_lt_of_le (by norm_num) (pow_le_exp 1.51 (by norm_num) 256 (by norm_num))
  have b : 25/6 < exp 1.44 := lt_of_lt_of_le (by norm_num) (pow_le_exp 1.44 (by norm_num) 128 (by norm_num))
  have c : 4 < exp 1.40 := lt_of_lt_of_le (by norm_num) (pow_le_exp 1.40 (by norm_num) 128 (by norm_num))
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [Real.lt_log_iff_exp_lt (by norm_num), exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    linarith

theorem j_linear {α : ℝ} (ha : 0 < α) (hu : α ≤ 1/4) (x : ℝ) :
    2*x + log α ≤ J α x := by
  have hi : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  unfold J
  rw [← log_exp (2*x), ← log_mul (exp_pos _).ne' ha.ne']
  apply log_le_log (by positivity)
  rw [two_mul, exp_add, sinh_eq]
  nlinarith [mul_eq_mul_left_iff.mpr (Or.inl hi : exp x * exp (-x) = 1 ∨ α = 0),
    mul_nonneg ha.le (sq_nonneg (exp (-x)))]

def big (m : ℕ) : ℝ := if m = 3 then 3.64 else 3.66
def loss (m : ℕ) : ℝ := if m = 3 then 1.51 else 1.44
structure Counts (m : ℕ) (α β : ℝ) : Prop where
  lower : 2/9 ≤ α
  upper : α ≤ 1/4
  sideLower : 2/9 ≤ β
  sideUpper : β ≤ 1/4
  cases' : (m = 3) ∨ (6/25 ≤ α ∧ (6/25 ≤ β ∨ α = 1/4))

theorem lineBounds {m : ℕ} {α β : ℝ} (h : Counts m α β) (x : ℝ) :
    t * (2*x - loss m) ≤ M α x ∧ x - loss m ≤ S α β x := by
  have ha := j_linear (show 0 < α by linarith [h.lower]) h.upper x
  have hb := j_linear (show 0 < β by linarith [h.sideLower]) h.sideUpper (x/2)
  have hc := j_linear (show 0 < α by linarith [h.lower]) h.upper (x/2)
  have h1 := log_bounds.1.trans_le (log_le_log (by norm_num) h.lower)
  have h2 := log_bounds.1.trans_le (log_le_log (by norm_num) h.sideLower)
  have hs : 0 < 1-s := by unfold s; linarith [tp]
  have hr : s < 0.3 := by unfold s; linarith [t_bounds.1]
  unfold S M loss
  by_cases he : m = 3
  · rw [if_pos he]
    constructor
    · exact mul_le_mul_of_nonneg_left (by linarith) tp.le
    · nlinarith [mul_le_mul_of_nonneg_left (show x - 1.51 ≤ J β (x/2) by linarith) sp.le,
        mul_le_mul_of_nonneg_left (show x - 1.51 ≤ J α (x/2) by linarith) hs.le]
  · rw [if_neg he]
    obtain ⟨ha', hb'⟩ := h.cases'.resolve_left he
    have hj := log_bounds.2.1.trans_le (log_le_log (by norm_num) ha')
    constructor
    · exact mul_le_mul_of_nonneg_left (by linarith) tp.le
    · rcases hb' with hv|hv
      · have hk := log_bounds.2.1.trans_le (log_le_log (by norm_num) hv)
        nlinarith [mul_le_mul_of_nonneg_left (show x - 1.44 ≤ J β (x/2) by linarith) sp.le,
          mul_le_mul_of_nonneg_left (show x - 1.44 ≤ J α (x/2) by linarith) hs.le]
      · have hk : -1.40 < log α := by rw [hv]; exact log_bounds.2.2
        nlinarith [mul_le_mul_of_nonneg_left (show x - 1.51 ≤ J β (x/2) by linarith) sp.le,
          mul_le_mul_of_nonneg_left (show x - 1.40 ≤ J α (x/2) by linarith) hs.le]

/-- If both endpoints are below an affine function, so is the entire chord. -/
lemma chord {F : ℝ → ℝ} (cv : ConvexOn ℝ univ F) {a b x r q : ℝ}
    (hab : a < b) (l : a ≤ x) (u : x ≤ b)
    (ha : F a < r*a+q) (hb : F b < r*b+q) : F x < r*x+q := by
  let A := (b-x)/(b-a)
  let B := (x-a)/(b-a)
  have h : 0 < b-a := by linarith
  have hp : 0 ≤ A := div_nonneg (by linarith) h.le
  have hq : 0 ≤ B := div_nonneg (by linarith) h.le
  have one : A + B = 1 := by unfold A B; field_simp; ring
  have xx : A*a+B*b=x := by unfold A B; field_simp; ring
  have hcv := cv.2 (mem_univ a) (mem_univ b) hp hq one
  simp only [smul_eq_mul, xx] at hcv
  refine hcv.trans_lt ?_
  have he : A*(r*a+q) + B*(r*b+q) = r*x+q := by linear_combination r*xx + q*one
  rcases hp.eq_or_lt with hp|hp
  · have hb' : B = 1 := by linarith
    nlinarith [mul_lt_mul_of_pos_left hb (by linarith : 0 < B), mul_le_mul_of_nonneg_left ha.le hp.le]
  · linarith [mul_lt_mul_of_pos_left ha hp, mul_le_mul_of_nonneg_left hb.le hq]

theorem short_lower {x : ℝ} (hx : 0 < x) (hu : x ≤ 0.7) :
    x^2/3 < g * log (cosh x) := by
  have p := logcosh_lower hx.le
  have r : (1/2-0.7^2/12)*x^2 ≤ log (cosh x) := by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 0.7^2-x^2 by nlinarith)]
  nlinarith [mul_lt_mul_of_pos_right gmin (show 0 < (1/2-0.7^2/12)*x^2 by positivity),
    mul_le_mul_of_nonneg_left r (show 0 ≤ g by linarith [gmin])]

theorem short_bridge {F : ℝ → ℝ} (cv : ConvexOn ℝ univ F)
    (h0 : ∀ z, 0 < z → z ≤ 0.7 → F z ≤ z^2/3)
    (h1 : F 1 < 0.29) (h2 : F 1.5 < 0.58) {x : ℝ}
    (hx : 0 < x) (hu : x ≤ 1.5) : F x < g * log (cosh x) := by
  rcases le_total x 0.7 with he|he
  · exact (h0 x hx he).trans_lt (short_lower hx he)
  have gp : 0 < g := by linarith [gmin]
  rcases le_total x 1 with he'|he'
  · have e := chord (r:=0.43) (q:=-0.137) cv (show (0.7:ℝ)<1 by norm_num) he he'
        (by linarith [h0 0.7 (by norm_num) le_rfl]) (by linarith)
    have low : 0.7^2/2 - 0.7^4/12 + (0.7-0.7^3/3)*(x-0.7) ≤ log (cosh x) := by
      linarith [logcosh_lower (show (0:ℝ) ≤ 0.7 by norm_num),logcosh_tangent he,
        mul_le_mul_of_nonneg_right (tlower (show (0:ℝ) ≤ 0.7 by norm_num)) (sub_nonneg.mpr he)]
    have pos : 0 ≤ log (cosh x) := log_nonneg (one_le_cosh x)
    linarith [mul_le_mul_of_nonneg_right gmin.le pos]
  · have e := chord (r:=0.55) (q:=-0.245) cv (show (1:ℝ)<1.5 by norm_num) he' hu
        (by linarith) (by linarith)
    have pos : 0 ≤ log (cosh x) := log_nonneg (one_le_cosh x)
    linarith [logcosh_lower (show (0:ℝ) ≤ 1 by norm_num),logcosh_tangent he',
      mul_le_mul_of_nonneg_right tanh_one.le (sub_nonneg.mpr he'),
      mul_le_mul_of_nonneg_right gmin.le pos]

theorem bridge {m : ℕ} {α β : ℝ} {F : ℝ → ℝ} (counts : Counts m α β)
    (cv : ConvexOn ℝ univ F)
    (h0 : ∀ z, 0 < z → z ≤ 0.7 → F z ≤ z^2/3)
    (h1 : F 1 < 0.29) (h2 : F 1.5 < 0.58) (h3 : F 5.15 < big m)
    (tail : ∀ z, 5.15 ≤ z → F z ≤ F 5.15 + (z-5.15))
    {x : ℝ} (hx : 0 < x) : F x < max (M α x) (S α β x) := by
  have lines := lineBounds counts x
  rcases le_total x 1.5 with a|a
  · exact ((short_bridge cv h0 h1 h2 hx a).trans_le (matching_lower counts.lower x)).trans_le (le_max_left _ _)
  rcases le_total x 5.15 with b|b
  · have e1 : F 1.5 < (2*t)*1.5+(-t*loss m) := by
      unfold loss; split <;> linarith [t_bounds.1]
    have e2 : F 5.15 < (2*t)*5.15+(-t*loss m) := by
      unfold loss; unfold big at h3; split <;> (rename_i hv; simp only [hv, ↓reduceIte] at h3; linarith [t_bounds.1])
    have e := chord cv (by norm_num : (1.5:ℝ)<5.15) a b e1 e2
    exact lt_of_lt_of_le (by linarith [lines.1] : F x < M α x) (le_max_left _ _)
  · have q : big m ≤ 5.15 - loss m := by unfold big loss; split <;> norm_num
    exact lt_of_lt_of_le (by linarith [tail x b, lines.2] : F x < S α β x) (le_max_right _ _)
end Square
end

/- ===== Counts ===== -/
noncomputable section
open Real
namespace Square

def coeff (m q : ℕ) : ℝ := (q:ℝ) * ((m:ℝ)-q) / (m:ℝ)^2
def αm (m : ℕ) := coeff m (m/2)
def βm (m : ℕ) := coeff m (if m % 4 = 2 then m/2 - 1 else m/2)

lemma coeff_formula {m q : ℕ} (hm : 0 < m) :
    coeff m q = 1/4 - ((m:ℝ)-2*(q:ℝ))^2/(4*(m:ℝ)^2) := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold coeff
  field_simp
  ring

lemma coeff_even {m : ℕ} (hm : 0 < m) (he : m%2 = 0) : αm m = 1/4 := by
  have eq : (m:ℝ) = 2 * ((m/2:ℕ):ℝ) := by exact_mod_cast (show m = 2*(m/2) by omega)
  unfold αm
  rw [coeff_formula hm, sub_eq_zero.mpr eq]
  simp

lemma coeff_odd {m : ℕ} (hm : 0 < m) (he : m%2 = 1) :
    αm m = 1/4 - 1/(4*(m:ℝ)^2) := by
  have eq : (m:ℝ) = 2 * ((m/2:ℕ):ℝ) + 1 := by exact_mod_cast (show m = 2*(m/2)+1 by omega)
  unfold αm
  rw [coeff_formula hm, show (m:ℝ)-2*((m/2:ℕ):ℝ) = 1 by linarith]; norm_num

lemma coeff_shift {m : ℕ} (hm : 3 ≤ m) (he : m%4 = 2) :
    βm m = 1/4 - 1/(m:ℝ)^2 := by
  have eq : (m:ℝ) = 2 * ((m/2 - 1:ℕ):ℝ) + 2 := by
    exact_mod_cast (show m = 2*(m/2-1)+2 by omega)
  unfold βm
  rw [if_pos he, coeff_formula (by omega : 0<m), show (m:ℝ)-2*((m/2 - 1:ℕ):ℝ) = 2 by linarith]
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  field_simp
  ring

lemma counts {m : ℕ} (hm : 3 ≤ m) : Counts m (αm m) (βm m) := by
  have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  by_cases he : m%4 = 2
  · rw [coeff_even (by omega : 0 < m) (by omega), coeff_shift hm he]
    have h6 : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
    have h : 1/(m:ℝ)^2 ≤ 1/36 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    refine ⟨by norm_num, le_rfl, by linarith, ?_, Or.inr ⟨by norm_num, Or.inr rfl⟩⟩
    exact sub_le_self _ (by positivity)
  have heq : βm m = αm m := by simp [βm,αm,he]
  rw [heq]
  by_cases hz : m%2 = 0
  · rw [coeff_even (by omega : 0 < m) hz]
    exact ⟨by norm_num, le_rfl, by norm_num, le_rfl, Or.inr ⟨by norm_num, Or.inr rfl⟩⟩
  rw [coeff_odd (by omega : 0 < m) (by omega)]
  have lb : 1/(4*(m:ℝ)^2) ≤ 1/36 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  refine ⟨by linarith,sub_le_self _ (by positivity), by linarith,sub_le_self _ (by positivity), ?_⟩
  by_cases h : m = 3
  · exact Or.inl h
  have h5 : (5:ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
  have lb' : 1/(4*(m:ℝ)^2) ≤ 1/100 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩

lemma J_original (α x : ℝ) : J α x =
    log (1 + α * (exp (2*x) - 1)^2 / exp (2*x)) := by
  unfold J
  rw [sinh_eq,exp_neg,two_mul,exp_add]
  congr 1
  have pos := exp_pos x
  field_simp
  ring
end Square
end

/- ===== Middle ===== -/
/-! Continuous part of the exclusion of the three middle price layers.
The row hypotheses will be discharged in FullMiddle. -/
noncomputable section
open Real Set Finset
namespace Square
abbrev Row := Fin 6 → ℝ
def ref (a b : ℝ) : Row := fun i => if i.val < 4 then a else b
def star : Row := ref 1 0
def row {m : ℕ} (Y : Rows m) (j : Fin m) : Row := fun i => Y i j

inductive Layer where
  | two | three | four
def price : Layer → ℝ
  | .two => 4*s
  | .three => √2
  | .four => 3*s + 2*t

theorem price_bounds (k : Layer) : 1 ≤ price k ∧ price k ≤ 2 := by
  have h := t_bounds
  cases k <;> simp only [price, s] <;> unfold t at * <;> constructor <;> linarith

def atOne : Layer → Row
  | .two => ref 0.70 0.70
  | .three => ref 0.75 0.94
  | .four => ref 0.86 1.18
def atHalf : Layer → Row
  | .two => ref 1.10 1.17
  | .three => ref 1.15 1.54
  | .four => ref 1.30 1.94
def atEnd : Layer → Row
  | .two => ref 4.62 5.17
  | .three => ref 4.62 6.45
  | .four => ref 4.66 8.09

/-- Every input to the analytic theorem is local to a single row. -/
structure Certified (k : Layer) (y : Row) : Prop where
  sectionEq : cost y = price k
  range : ∀ i, 0 ≤ y i ∧ y i ≤ cap (price k) i
  moment : bound (price k) y ≤ 1/3
  one : H 1 (price k) (atOne k) y < 0.29
  half : H 1.5 (price k) (atHalf k) y < 0.58
  last : H 5.15 (price k) (atEnd k) y < (match k with | .two => 3.66 | _ => 3.64)
  noStar : k = .two → y ≠ star → H 5.15 (price k) (ref 4.47 5.34) y < 3.64
  starRow : k = .two → y = star → H 5.15 (price k) (ref 4.75 4.94) y < 3.378
  mixed : k = .two → H 5.15 (price k) (ref 4.75 4.94) y < 3.750

variable {m : ℕ} [NeZero m]
theorem anchor {Y : Rows m} {c x b : ℝ} {r : Row}
    (h : ∀ j, H x c r (row Y j) < b) : N Y c x < b := by
  apply (mul_lt_mul_iff_right₀ (mp m)).mp
  refine (tangent Y c x r).trans_lt ?_
  have he : (m:ℝ) * b = ∑ _j : Fin m, b := by simp
  rw [he]
  exact sum_lt_sum_of_nonempty univ_nonempty fun j _ => h j

lemma star_sum {f : Fin 3 → ℝ} (sm : ∃ j, f j < 3.378) (hi : ∀ j, f j < 3.750) :
    ∑ j, f j < (3:ℝ) * 3.64 := by
  obtain ⟨j,hj⟩ := sm
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f 0 + (f 1 + f 2) < _
  rcases e with rfl|rfl|rfl <;> linarith

lemma end_three {Y : Rows 3} (cert : ∀ j, Certified .two (row Y j)) :
    N Y (price .two) 5.15 < 3.64 := by
  by_cases hs : ∃ j, row Y j = star
  · obtain ⟨j,hj⟩ := hs
    apply (mul_lt_mul_iff_right₀ (mp 3)).mp
    refine (tangent Y _ _ (ref 4.75 4.94)).trans_lt ?_
    rw [Nat.cast_ofNat]
    exact star_sum (f := fun i => H 5.15 (price .two) (ref 4.75 4.94) (row Y i))
      ⟨j,(cert j).starRow rfl hj⟩ (fun i => (cert i).mixed rfl)
  · exact anchor (r:=ref 4.47 5.34) (fun j => (cert j).noStar rfl (fun e => hs ⟨j,e⟩))

theorem final_anchor {k : Layer} {Y : Rows m} (cert : ∀ j, Certified k (row Y j)) :
    N Y (price k) 5.15 < big m := by
  cases k with
  | two =>
    by_cases hm : m = 3
    · subst m; exact end_three cert
    · simp only [big,hm,↓reduceIte]
      exact anchor (r:=atEnd .two) (fun j => (cert j).last)
  | three =>
    have h : N Y (price .three) 5.15 < 3.64 := anchor (r:=atEnd .three) (fun j => (cert j).last)
    unfold big; split <;> linarith
  | four =>
    have h : N Y (price .four) 5.15 < 3.64 := anchor (r:=atEnd .four) (fun j => (cert j).last)
    unfold big; split <;> linarith

/-- For ANY list length ≥ 3 and every real L > 0, the row checks suffice.
No real-range convexity, interpolation, tail or parity facts are additional inputs. -/
theorem exclude_middle {k : Layer} {Y : Rows m} (hm : 3 ≤ m)
    (cert : ∀ j, Certified k (row Y j)) {x : ℝ} (hx : 0 < x) :
    N Y (price k) x < max (M (αm m) x) (S (αm m) (βm m) x) := by
  have cen : ∀ j i, |centered (price k) (row Y j) i| ≤ 1 := by
    intro j i
    obtain ⟨lo,hi⟩ := (cert j).range i
    obtain ⟨h1,h2⟩ := price_bounds k
    unfold cap at hi
    unfold centered
    rw [abs_le]
    split at hi <;> constructor <;> linarith
  exact bridge (counts hm) (N_convex Y _)
    (small Y (fun j => (cert j).sectionEq) cen (fun j => (cert j).moment))
    (anchor (r:=atOne k) (fun j => (cert j).one))
    (anchor (r:=atHalf k) (fun j => (cert j).half))
    (final_anchor cert)
    (fun _ h => N_tail Y (price_bounds k).1 h (fun i j => ((cert j).range i).2)) hx

end Square
end

/- ===== Extremes ===== -/
noncomputable section
open Real Set Finset
namespace Square

/-- New polynomial shortcut for page 3. No differentiation of the comparison needed. -/
theorem side_small {d : ℝ} (h : 1 < d) (u : d ≤ 32) :
    let X := (d-1)^2/d
    log (1+X/4) < t*log (1+2/9*X*(X+4)) := by
  intro X
  have hpos : 0 < d := by linarith
  have hp : 0 < X := div_pos (pow_pos (by linarith) _) hpos
  have hu : X ≤ 961/32 := by
    unfold X; rw [div_le_iff₀ hpos]; nlinarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 32*d-1 by linarith)]
  have he : (1+X/4)^5 < (1+2/9*X*(X+4))^2 := by
    have he' : 0 < 619/20736 - X/1024 := by linarith
    have idn : (1+2/9*X*(X+4))^2 - (1+X/4)^5 =
        X^4*(619/20736-X/1024) + 619/2592*X^3 + 395/648*X^2 + 19/36*X := by ring
    apply sub_pos.mp; rw [idn]; positivity
  have hlog := Real.log_lt_log (by positivity) he
  rw [log_pow, log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hnon : 0 ≤ log (1+2/9*X*(X+4)) := Real.log_nonneg (by nlinarith)
  linarith [mul_le_mul_of_nonneg_right (show 2/5 ≤ t by linarith [t_bounds.1]) hnon]

lemma cosh_scale {x u : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ u) (hu : u ≤ 1) :
    cosh (u*x) - 1 ≤ u^2 * (cosh x - 1) := by
  have hcv : ConvexOn ℝ (Ici 0) sinh := by
    apply convexOn_of_deriv2_nonneg' (convex_Ici (0:ℝ)) differentiable_sinh.differentiableOn
    · rw [Real.deriv_sinh]; exact differentiable_cosh.differentiableOn
    · intro z hz
      change 0 ≤ deriv (deriv sinh) z
      rw [Real.deriv_sinh, Real.deriv_cosh]
      exact sinh_nonneg_iff.mpr hz
  have h := hcv.2 (show x/2 ∈ Ici (0:ℝ) by exact div_nonneg hx (by norm_num)) left_mem_Ici hl
      (sub_nonneg.mpr hu) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sinh_zero] at h
  have h1 : 0 ≤ sinh (u*(x/2)) := sinh_nonneg_iff.mpr (by positivity)
  have eq (z : ℝ) : cosh z - 1 = 2 * sinh (z/2)^2 := by
    have hh := cosh_two_mul (z/2)
    rw [show 2*(z/2)=z by ring] at hh
    linarith [cosh_sq_sub_sinh_sq (z/2)]
  rw [eq, eq, show u*x/2 = u*(x/2) by ring]
  nlinarith [pow_le_pow_left₀ h1 h 2]

lemma tanh_identity (x : ℝ) : tanh x ^ 2 = 1 - (cosh x)⁻¹ ^ 2 := by
  rw [tanh_eq_sinh_div_cosh,div_pow, inv_pow]
  have hp := cosh_pos x
  field_simp
  linarith [cosh_sq_sub_sinh_sq x]

lemma matching_drop {x R χ : ℝ} (hx : 0 < x) (hr : 0 ≤ R) (hr' : R ≤ 5*t/6)
    (hh : χ ≤ 4*s+2*t*(cosh x)⁻¹+
      R/(3/4)*(exp (-(3/4)*x)-1+(cosh x)⁻¹*(exp (3/4*x)-1))) :
    3*t/8*tanh x ^ 2 < 2-χ := by
  let v := (cosh x)⁻¹
  have vp : 0 < v := inv_pos.mpr (cosh_pos x)
  have vu : v < 1 := inv_lt_one_of_one_lt₀ (one_lt_cosh.mpr hx.ne')
  have eq : v * cosh x = 1 := inv_mul_cancel₀ (cosh_pos _).ne'
  have he : exp (-(3/4)*x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have ch := cosh_scale hx.le (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
  have ch' : exp (-(3/4)*x) + exp (3/4*x) = 2*cosh (3/4*x) := by
    rw [cosh_eq,neg_mul]; ring
  have c : exp (-(3/4)*x)-1 + v*(exp (3/4*x)-1) ≤ 2*(3/4)^2*(1-v) := by
    linarith [mul_nonneg (sub_nonneg.mpr vu.le) (sub_nonneg.mpr he),
      mul_le_mul_of_nonneg_left ch vp.le, congrArg (fun z => v*z) ch',
      eq]
  have hχ : χ ≤ 4*s + 2*t*v + 2*R*(3/4)*(1-v) := by
    change χ ≤ 4*s+2*t*v+R/(3/4)*(exp (-(3/4)*x)-1+v*(exp (3/4*x)-1)) at hh
    linarith [mul_le_mul_of_nonneg_left c hr]
  have d : 3*t/4*(1-v) ≤ 2-χ := by
    unfold s at hχ
    linarith [mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr vu.le)]
  rw [tanh_identity]
  change 3*t/8*(1-v^2) < _
  linarith [mul_pos tp (sq_pos_of_pos (sub_pos.mpr vu))]

/-- The exact exponential secant used in the proof, including negative x. -/
lemma secant {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 3/4) (x : ℝ) :
    exp (p*x) ≤ 1+(p/(3/4))*(exp ((3/4)*x)-1) := by
  have h := convexOn_exp.2 (mem_univ (3/4*x)) (mem_univ 0)
    (show 0 ≤ p/(3/4) by positivity) (show 0 ≤ 1-p/(3/4) by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero,add_zero,exp_zero] at h
  rw [show (p/(3/4))*(3/4*x) = p*x by ring] at h
  linarith

/-- A uniform rounding penalty in the odd case. -/
lemma odd_penalty {n z : ℝ} (hn : 3 ≤ n) (hz : 0 ≤ z) (hu : z ≤ 1) :
    -n*log (1-z/n^2) ≤ 3/8*z := by
  have np : 0 < n := by linarith
  have hp : 0 < n^2-z := by nlinarith
  have hq : 0 < 1-z/n^2 := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [log_inv] at h
  have eq : (1-z/n^2)⁻¹ - 1 = z/(n^2-z) := by
    have idn : 1-z/n^2 = (n^2-z)/n^2 := by field_simp
    rw [idn,inv_div]; field_simp; ring
  rw [eq] at h
  have e : n * (z/(n^2-z)) ≤ 3/8*z := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right (show n ≤ 3/8*(n^2-z) by nlinarith) hz]
  linarith [mul_le_mul_of_nonneg_left h np.le]
end Square
end

/- ===== Side ===== -/
noncomputable section
open Real Set Finset
namespace Square

/-- The four inequalities use cyclic order 0,1,2,3. -/
def triangle (u v r : ℝ) : Prop := |u - v| ≤ r ∧ r ≤ u+v
def Feasible (y : Row) : Prop :=
  (∀ i : Fin 6, i.val < 4 → 0 ≤ y i ∧ y i ≤ 1) ∧
  triangle (y 0) (y 1) (y 4) ∧ triangle (y 1) (y 2) (y 5) ∧
  triangle (y 2) (y 3) (y 4) ∧ triangle (y 3) (y 0) (y 5)

theorem bounds_of_faces {y : Row} (h : Feasible y) (i : Fin 6) :
    0 ≤ y i ∧ y i ≤ cap (cost y) i := by
  obtain ⟨a,h0,h1,h2,h3⟩ := h
  unfold cap
  split
  · exact a _ (by assumption)
  · rename_i h4
    have h4' := (abs_nonneg _).trans h0.1
    have h5' := (abs_nonneg _).trans h1.1
    have k4 := mul_nonneg tp.le h4'
    have k5 := mul_nonneg tp.le h5'
    have sum4 := mul_le_mul_of_nonneg_left (add_le_add h0.2 h2.2) sp.le
    have sum5 := mul_le_mul_of_nonneg_left (add_le_add h1.2 h3.2) sp.le
    have w4 : (2*s+t)*y 4=y 4 := by unfold s; ring
    have w5 : (2*s+t)*y 5=y 5 := by unfold s; ring
    have eq : i = 4 ∨ i = 5 := by omega
    rcases eq with rfl|rfl
    · refine ⟨h4', ?_⟩
      simp [cost, Fin.sum_univ_succ, w]
      linarith
    · refine ⟨h5', ?_⟩
      simp [cost, Fin.sum_univ_succ, w]
      linarith

lemma side_chord {y x : ℝ} (p : 0 ≤ y) (q : y ≤ 1) :
    exp (x*y) ≤ 1+(exp x - 1)*y := by
  have h := convexOn_exp.2 (mem_univ x) (mem_univ 0) p (sub_nonneg.mpr q) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero] at h
  rw [mul_comm]
  linarith

lemma H_form (y : Row) (x c r : ℝ) :
    H x c (fun _ => r) y =
      2*r-2-c*x+cost (fun i => exp (x*y i-r)) := by
  unfold H cost
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,mass,mul_one]
  ring

lemma side_row {y : Row} (fe : Feasible y) (pr : cost y = 1) (x : ℝ) :
    H x 1 (fun _ => log ((exp x+1)/2)) y ≤ 2*log ((exp x+1)/2)-x := by
  have dp : 0 < (exp x+1)/2 := by positivity
  rw [H_form]
  have hχ : cost (fun i => exp (x * y i - log ((exp x+1)/2))) ≤ 2 := by
    unfold cost
    simp only [exp_sub, exp_log dp]
    simp only [div_eq_mul_inv,←mul_assoc,←sum_mul]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv (exp x + 1) 2, div_le_iff₀ dp]
    have e : (∑ i, w i * exp (x*y i)) ≤ ∑ i, (w i + (exp x - 1)*(w i*y i)) := by
      apply sum_le_sum
      intro i _
      obtain ⟨p,q⟩ := bounds_of_faces fe i
      rw [pr] at q
      have eq : cap 1 i = 1 := by unfold cap; split <;> rfl
      rw [eq] at q
      linarith [mul_le_mul_of_nonneg_left (side_chord (x:=x) p q) (wp i).le]
    rw [sum_add_distrib,mass,← mul_sum] at e
    unfold cost at pr
    rw [pr] at e
    linarith
  linarith

variable {m : ℕ} [NeZero m]
theorem side_half (Y : Rows m) (fe : ∀ j, Feasible (row Y j))
    (pr : ∀ j, cost (row Y j) = 1) (x : ℝ) :
    N Y 1 x ≤ 2*log ((exp x+1)/2)-x := by
  apply (mul_le_mul_iff_right₀ (mp m)).mp
  refine (tangent Y _ _ (fun _ => log ((exp x+1)/2))).trans ?_
  have h := Finset.sum_le_sum (s:=univ) (fun j _ => side_row (fe j) (pr j) x)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

/-- No finite certificates are needed for this whole section and parameter range. -/
theorem exclude_one_to_32 {Y : Rows m} (hm : 3 ≤ m) (fe : ∀ j, Feasible (row Y j))
    (pr : ∀ j, cost (row Y j) = 1) {x : ℝ} (hx : 0 < x) (hu : exp x ≤ 32) :
    N Y 1 x < M (αm m) x := by
  let d := exp x
  let X := (d-1)^2/d
  have dp : 0 < d := exp_pos x
  have h : 1 < d := Real.one_lt_exp_iff.mpr hx
  have e : 2*log ((exp x+1)/2)-x = log (1+X/4) := by
    have q : 1+X/4 = ((d+1)/2)^2/d := by unfold X; field_simp; ring
    rw [q, log_div (by positivity) dp.ne', log_pow]
    unfold d
    rw [log_exp]
    norm_num
  have r : 1+2/9*X*(X+4) = 1+2/9*(exp (2*x)-1)^2/exp (2*x) := by
    rw [two_mul, exp_add]
    unfold X d
    have hd := exp_pos x
    field_simp
    ring
  have v := side_small h hu
  change log (1+X/4) < t*log (1+2/9*X*(X+4)) at v
  rw [r, ← J_original] at v
  refine (side_half Y fe pr x).trans_lt (e.trans_lt (v.trans_le ?_))
  apply mul_le_mul_of_nonneg_left _ tp.le
  unfold J
  apply log_le_log (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (counts hm).lower (sq_nonneg (sinh x))]

end Square
end

/- ===== Strict ===== -/
noncomputable section
open Real Set Finset
namespace Square
variable {m : ℕ} [NeZero m]
lemma logMean_strict (f h : Fin m → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (one : a+b=1)
    (same : ∃ j, f j = h j) (diff : ∃ j, f j ≠ h j) :
    logMean (fun j => a*f j + b*h j) < a*logMean f + b*logMean h := by
  let k := fun j => a*f j + b*h j
  let r := a*log (Z f) + b*log (Z h)
  have bad : ∃ j, f j - log (Z f) ≠ h j - log (Z h) := by
    by_contra! hc
    obtain ⟨j,hj⟩ := same
    obtain ⟨l,hl⟩ := diff
    apply hl
    linarith [hc j,hc l]
  have L : (∑ j, exp (k j - r)) < 1 := by
    calc
      _ < ∑ j, (a*exp (f j - log (Z f)) + b*exp (h j - log (Z h))) := by
        apply sum_lt_sum
        · intro j _
          have hc := convexOn_exp.2 (mem_univ (f j - log (Z f))) (mem_univ (h j - log (Z h))) ha.le hb.le one
          simp only [smul_eq_mul] at hc
          unfold k r
          convert hc using 2
          ring
        · obtain ⟨j,hj⟩ := bad
          refine ⟨j,mem_univ j,?_⟩
          have hc := strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hj ha hb one
          simp only [smul_eq_mul] at hc
          unfold k r
          convert hc using 2
          ring
      _ = 1 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, normalized, normalized]; linarith
  have hZ : Z k < exp r := by
    simp only [exp_sub, div_eq_mul_inv, ← sum_mul] at L
    rw [← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), one_mul] at L
    exact L
  have hh := (log_lt_iff_lt_exp (Zpos k)).mpr hZ
  unfold r at hh
  change logMean k < _
  unfold logMean
  linarith [congrArg (fun z : ℝ => z * log (m:ℝ)) one]

/-- Strict convexity when a row changes and at least one other row stays fixed.
In a common-price slice no maximizer can have a non-extreme row. -/
theorem row_strict (U V : Rows m) {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (one : a+b=1) (hx : 0 < x)
    (same : ∃ j, ∀ i, U i j = V i j) (diff : ∃ i j, U i j ≠ V i j) :
    N (fun i j => a*U i j+b*V i j) c x < a*N U c x + b*N V c x := by
  let F : Rows m := fun i j => x * U i j
  let G : Rows m := fun i j => x * V i j
  have h : agg (fun i j => a*F i j + b*G i j) < a*agg F + b*agg G := by
    unfold agg cost
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_lt_sum
    · intro i _
      exact (mul_le_mul_of_nonneg_left (logMean_combo (F i) (G i) ha.le hb.le one) (wp i).le).trans
        (le_of_eq (by ring))
    · obtain ⟨j,hj⟩ := same
      obtain ⟨i,l,hl⟩ := diff
      refine ⟨i,mem_univ _,?_⟩
      have a1 : F i j = G i j := by unfold F G; rw [hj]
      have a2 : F i l ≠ G i l := fun e => hl (mul_left_cancel₀ hx.ne' e)
      exact (mul_lt_mul_of_pos_left (logMean_strict (F i) (G i) ha hb one ⟨j,a1⟩ ⟨l,a2⟩)
        (wp i)).trans_eq (by ring)
  have idn : (fun i j => x * (a*U i j + b*V i j)) = (fun i j => a*F i j + b*G i j) := by
    funext i j; unfold F G; ring
  unfold N
  rw [idn]
  change _ < a*(agg F - c*x) + b*(agg G - c*x)
  linarith [congrArg (fun z : ℝ => z * (c*x)) one]

end Square
end
end

/- Heddon/Boxes.lean -/
section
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
end

/- Heddon/Menu.lean -/
section
open Real Finset
namespace Square
abbrev V := Fin 15
abbrev K := Fin 7
def dataV : V → Fin 6 → ℕ := ![
  ![0,0,0,0,0,0],
  ![1,1,0,0,0,1], ![0,1,1,0,1,0], ![0,0,1,1,0,1], ![1,0,0,1,1,0],
  ![1,1,1,1,0,0],
  ![1,0,1,0,1,1], ![0,1,0,1,1,1],
  ![0,1,1,1,1,1], ![1,0,1,1,1,1], ![1,1,0,1,1,1], ![1,1,1,0,1,1],
  ![1,1,1,1,2,0], ![1,1,1,1,0,2], ![1,1,1,1,2,2]]
def key : V → K := ![0,1,1,1,1,2,3,3,4,4,4,4,5,5,6]
def repV : K → V := ![0,1,5,6,8,12,14]
def num : Layer → K | .two => 2 | .three => 3 | .four => 4
noncomputable def pt (i : V) : Row := fun j => dataV i j
noncomputable def level (k : K) : ℝ := cost (pt (repV k))
noncomputable def cross (i j : V) (c : ℝ) : Row :=
  let r := (c-level (key i))/(level (key j)-level (key i))
  fun n => (1-r)*pt i n + r*pt j n
def Candidate (k : K) (y : Row) : Prop :=
  (∃ i, key i = k ∧ y = pt i) ∨
  ∃ i j, key i < k ∧ k < key j ∧ y = cross i j (level k)
namespace Box
def ptB (i : V) : R := fun j => lit (dataV i j)
def lv (k : K) := dot (ptB (repV k))
def crossB (i j : V) (k : K) : R :=
  let r := quot (sub (lv k) (lv (key i))) (sub (lv (key j)) (lv (key i)))
  fun n => plus (mul (sub (lit 1) r) (ptB i n)) (mul r (ptB j n))
def checkV (k : K) (p : R → Bool) :=
  (List.finRange 15).all fun i => if key i = k then p (ptB i) else true
def checkX (k : K) (p : R → Bool) :=
  (List.finRange 15).all fun i =>
   if key i < k then (List.finRange 15).all fun j =>
     if k < key j then p (crossB i j k) else true
   else true
def quad (a : I) := mul a a
def cube (a : I) := mul (quad a) a
def moment (c : I) (y : R) :=
  let z := mul c (dec 500)
  let a := fun i => sub (y i) z
  let b := fun i => sub z (y i)
  let q := fun i => plus (quad (a i)) (quad (b i))
  let m := sub (dot (fun i => cube (a i))) (dot (fun i => cube (b i)))
  le (plus (plus (mul (lit 600) (dot q)) (mul (lit 140) m))
        (mul (lit 49) (dot (fun i => quad (q i))))) (lit 400)
def refB (a b : I) : R := fun i => if i.val < 4 then a else b
def chi (x : I) (r y : R) := dot fun i => e (mul x (y i)) (r i)
def testH (c : I) (y : R) (x a b limit : ℕ) :=
  let r := refB (dec a) (dec b)
  lt (plus (dot r) (chi (dec x) r y)) (plus (plus (lit 2) (mul c (dec x))) (dec limit))
def base (k : Layer) (y : R) :=
  let c := lv (num k)
  let h := testH c y
  moment c y && match k with
  | .two => h 1000 700 700 290 && h 1500 1100 1170 580 && h 5150 4620 5170 3660 &&
    h 5150 4750 4940 3750
  | .three => h 1000 750 940 290 && h 1500 1150 1540 580 && h 5150 4620 6450 3640
  | .four => h 1000 860 1180 290 && h 1500 1300 1940 580 && h 5150 4660 8090 3640
def noStarB (y : R) := testH (lv 2) y 5150 4470 5340 3640
def starB := testH (lv 2) (ptB 5) 5150 4750 4940 3378
def sideB (y : R) := lt (chi (dec 3400) (fun _ => dec 3400) y) (dec 800)
def matchB (y : R) :=
  (List.finRange 6).all (fun i =>
    if i.val < 4 then le (dec 250) (y i) else le (lit 1) (y i) && le (y i) (dec 1750)) &&
    le (mul (lit 6) (plus (y 4) (y 5))) (lit 17)
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
theorem strict : (List.finRange 7).all (fun i => (List.finRange 7).all fun j =>
    if i < j then lt (lv i) (lv j) else true) = true := by decide +kernel
end Box
end Square
end

/- Heddon/Checked.lean -/
section
namespace Square.Box
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
theorem c2 : checkX 2 (base .two) = true := by decide +kernel
theorem c3 : checkX 3 (base .three) = true := by decide +kernel
theorem c4 : checkX 4 (base .four) = true := by decide +kernel
theorem cv (k : Layer) : checkV (num k) (base k) = true := by cases k <;> decide +kernel
theorem cx (k : Layer) : checkX (num k) (base k) = true := by
  cases k; exact c2; exact c3; exact c4
theorem nc : checkX 2 noStarB = true := by decide +kernel
theorem sc : starB = true := by decide +kernel
theorem si : checkX 1 sideB = true := by decide +kernel
theorem mc : (List.finRange 15).all (fun i => if key i < 5 ∧ i ≠ 5 then
    matchB (crossB i 14 5) else true) = true := by decide +kernel
end Square.Box
end

/- Heddon/Faces.lean -/
section
open Real Finset
noncomputable section
namespace Square
lemma cost6 (y : Row) : cost y =
    s*(y 0 + y 1 + y 2 + y 3) + t*(y 4 + y 5) := by
  simp [cost,Fin.sum_univ_succ,w]; ring
set_option maxHeartbeats 1500000
def six (a b c d e f : ℝ) : Row := fun i =>
  if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else if i.val=3 then d
  else if i.val=4 then e else f
lemma showV (i : V) : pt i = (![six 0 0 0 0 0 0,
    six 1 1 0 0 0 1,
    six 0 1 1 0 1 0,
    six 0 0 1 1 0 1,
    six 1 0 0 1 1 0,
    six 1 1 1 1 0 0,
    six 1 0 1 0 1 1,
    six 0 1 0 1 1 1,
    six 0 1 1 1 1 1,
    six 1 0 1 1 1 1,
    six 1 1 0 1 1 1,
    six 1 1 1 0 1 1,
    six 1 1 1 1 2 0,
    six 1 1 1 1 0 2,
    six 1 1 1 1 2 2] : V → Row) i := by
  funext j
  have l (x : ℕ) (h : x ≤ 2) : (x:ℝ) = if x=0 then 0 else if x=1 then 1 else 2 := by
    have hh : x = 0 ∨ x=1 ∨ x=2 := by omega
    rcases hh with rfl|rfl|rfl <;> norm_num
  have bnd : ∀ i j, dataV i j ≤ 2 := by decide +kernel
  rw [pt,l _ (bnd i j)]
  fin_cases i <;> fin_cases j <;> rfl
lemma level_eval : level = ![0,1,price .two,price .three,price .four,2,2*√2] := by
  funext k; fin_cases k
  · change cost (pt 0) = 0
    rw [cost6,showV]
    change s*(0+0+0+0)+t*(0+0) = _
    norm_num [price,s,t]
  · change cost (pt 1) = 1
    rw [cost6,showV]
    change s*(1+1+0+0)+t*(0+1) = _
    norm_num [price,s,t]
  · change cost (pt 5) = price .two
    rw [cost6,showV]
    change s*(1+1+1+1)+t*(0+0) = _
    norm_num [price,s,t]; ring
  · change cost (pt 6) = price .three
    rw [cost6,showV]
    change s*(1+0+1+0)+t*(1+1) = _
    norm_num [price,s,t]; ring
  · change cost (pt 8) = price .four
    rw [cost6,showV]
    change s*(0+1+1+1)+t*(1+1) = _
    norm_num [price,s,t]; ring
  · change cost (pt 12) = 2
    rw [cost6,showV]
    change s*(1+1+1+1)+t*(2+0) = _
    norm_num [price,s,t]; ring
  · change cost (pt 14) = 2*√2
    rw [cost6,showV]
    change s*(1+1+1+1)+t*(2+2) = _
    norm_num [price,s,t]; ring
lemma key_cost (i : V) : cost (pt i) = level (key i) := by
  rw [level_eval,cost6,showV]
  fin_cases i
  · change s*(0+0+0+0)+t*(0+0) = 0
    norm_num [price,s,t]
  · change s*(1+1+0+0)+t*(0+1) = 1
    norm_num [price,s,t]
  · change s*(0+1+1+0)+t*(1+0) = 1
    norm_num [price,s,t]
  · change s*(0+0+1+1)+t*(0+1) = 1
    norm_num [price,s,t]
  · change s*(1+0+0+1)+t*(1+0) = 1
    norm_num [price,s,t]
  · change s*(1+1+1+1)+t*(0+0) = price .two
    norm_num [price,s,t]; ring
  · change s*(1+0+1+0)+t*(1+1) = price .three
    norm_num [price,s,t]; ring
  · change s*(0+1+0+1)+t*(1+1) = price .three
    norm_num [price,s,t]; ring
  · change s*(0+1+1+1)+t*(1+1) = price .four
    norm_num [price,s,t]; ring
  · change s*(1+0+1+1)+t*(1+1) = price .four
    norm_num [price,s,t]; ring
  · change s*(1+1+0+1)+t*(1+1) = price .four
    norm_num [price,s,t]; ring
  · change s*(1+1+1+0)+t*(1+1) = price .four
    norm_num [price,s,t]; ring
  · change s*(1+1+1+1)+t*(2+0) = 2
    norm_num [price,s,t]; ring
  · change s*(1+1+1+1)+t*(0+2) = 2
    norm_num [price,s,t]; ring
  · change s*(1+1+1+1)+t*(2+2) = 2*√2
    norm_num [price,s,t]; ring
lemma level_price (k : Layer) : level (num k) = price k := by
  rw [level_eval]; cases k <;> rfl
lemma price1 : level 1 = 1 := by rw [level_eval]; rfl
lemma price5 : level 5 = 2 := by rw [level_eval]; rfl
lemma key0 (i : V) (h : key i = 0) : i = 0 := by revert h; fin_cases i <;> decide
lemma key2 (i : V) (h : key i = 2) : i = 5 := by revert h; fin_cases i <;> decide
lemma key6 (i : V) (h : key i = 6) : i = 14 := by revert h; fin_cases i <;> decide
lemma star_eq : pt 5 = star := by rw [showV]; funext i; fin_cases i <;> rfl
lemma feasibleV (i : V) : Feasible (pt i) := by
  rw [showV]; fin_cases i
  · change Feasible (six 0 0 0 0 0 0)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 1 1 0 0 0 1)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 0 1 1 0 1 0)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 0 0 1 1 0 1)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 1 0 0 1 1 0)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 1 1 1 1 0 0)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 1 0 1 0 1 1)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 0 1 0 1 1 1)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 0 1 1 1 1 1)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 1 0 1 1 1 1)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 1 1 0 1 1 1)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 1 1 1 0 1 1)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 1 1 1 1 2 0)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 1 1 1 1 0 2)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
  · change Feasible (six 1 1 1 1 2 2)
    norm_num [Feasible,Fin.forall_fin_succ,six,triangle]
namespace Box
lemma vtx (i : V) (n : Fin 6) : Has (ptB i n) (pt i n) := hh _
lemma lvH (i : K) : Has (lv i) (level i) := dotH (vtx _)
lemma ltB {i j : K} (h : i < j) : lt (lv i) (lv j) = true := by
  simpa [h] using (List.all_eq_true.mp (List.all_eq_true.mp strict i (List.mem_finRange i))
    j (List.mem_finRange j))
end Box
lemma level_inc : StrictMono level := fun i j h => (Box.lvH i).lt (Box.lvH j) (Box.ltB h)
lemma cost_mix (a b : ℝ) (u v : Row) :
    cost (fun i => a*u i + b*v i) = a*cost u + b*cost v := by
  rw [cost6,cost6,cost6]; ring
lemma cross_cost {i j : V} (h : key i < key j) (c : ℝ) : cost (cross i j c) = c := by
  unfold cross
  rw [cost_mix,key_cost,key_cost]
  have hd := sub_pos.mpr (level_inc h)
  field_simp; ring
lemma mix_ok {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b=1)
    {u v : Row} (hu : Feasible u) (hv : Feasible v) :
    Feasible fun i => a*u i+b*v i := by
  have step {p q r d e f : ℝ} (hp : triangle p q r) (hd : triangle d e f) :
      triangle (a*p+b*d) (a*q+b*e) (a*r+b*f) := by
    unfold triangle at *
    rw [abs_le] at *
    obtain ⟨⟨h1,h2⟩,h3⟩ := hp
    obtain ⟨⟨k1,k2⟩,k3⟩ := hd
    exact ⟨⟨by linarith [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left k1 hb],
      by linarith [mul_le_mul_of_nonneg_left h2 ha,mul_le_mul_of_nonneg_left k2 hb]⟩,
      by linarith [mul_le_mul_of_nonneg_left h3 ha,mul_le_mul_of_nonneg_left k3 hb]⟩
  obtain ⟨p,q,r,d,e⟩ := hu; obtain ⟨P,Q,R,D,E⟩ := hv
  refine ⟨?_,step q Q,step r R,step d D,step e E⟩
  intro i hi
  exact ⟨add_nonneg (mul_nonneg ha (p i hi).1) (mul_nonneg hb (P i hi).1),
    by linarith [mul_le_mul_of_nonneg_left (p i hi).2 ha,mul_le_mul_of_nonneg_left (P i hi).2 hb]⟩
lemma weightIn {a b c : ℝ} (h : a < b) (hl : a ≤ c) (hu : c ≤ b) :
    0 ≤ (c-a)/(b-a) ∧ (c-a)/(b-a) ≤ 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.le),
    (div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith)⟩
lemma cand_ok {k : K} {y : Row} (h : Candidate k y) : Feasible y ∧ cost y = level k := by
  rcases h with ⟨i,rfl,rfl⟩|⟨i,j,lo,hi,rfl⟩
  · exact ⟨feasibleV _,key_cost _⟩
  have hr := weightIn (level_inc (lo.trans hi)) (level_inc lo).le (level_inc hi).le
  exact ⟨mix_ok (sub_nonneg.mpr hr.2) hr.1 (by ring) (feasibleV i) (feasibleV j),
    cross_cost (lo.trans hi) _⟩
namespace Box
lemma interp {i j : V} {k : K} (h : key i < k) (g : k < key j) (n : Fin 6) :
    Has (crossB i j k n) (cross i j (level k) n) := by
  have h1 := level_inc h
  have h2 := level_inc g
  have h3 := h1.trans h2
  have sep : (lv (key i)).2 < (lv (key j)).1 := of_decide_eq_true (ltB (h.trans g))
  have H := ((lvH k).minus (lvH (key i)) h1.le).ratio
    ((lvH (key j)).minus (lvH (key i)) h3.le) (Nat.sub_pos_of_lt sep)
  have r := weightIn h3 h1.le h2.le
  have one : Has (lit 1) 1 := by simpa using hh 1
  exact ((one.minus H r.2).times (vtx i n)).add (H.times (vtx j n))
lemma fromX {i j : V} {k : K} {p : R → Bool} (b : checkX k p = true)
    (h : key i < k) (g : k < key j) : p (crossB i j k) = true := by
  have H := List.all_eq_true.mp b i (List.mem_finRange i)
  rw [if_pos h] at H
  simpa [g] using List.all_eq_true.mp H j (List.mem_finRange j)
lemma fromC {k : K} {p : R → Bool} (a : checkV k p = true) (b : checkX k p = true)
    {y : Row} (c : Candidate k y) : ∃ r, (∀ i, Has (r i) (y i)) ∧ p r = true := by
  rcases c with ⟨i,h,rfl⟩|⟨i,j,h,g,rfl⟩
  · exact ⟨ptB i,vtx i,by simpa [h] using List.all_eq_true.mp a i (List.mem_finRange i)⟩
  exact ⟨_,interp h g,fromX b h g⟩
end Box
end Square
end
end

/- Heddon/Sound.lean -/
section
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
end
end

/- Heddon/FullMiddle.lean -/
section
open Real Finset
noncomputable section
namespace Square
lemma range2 {y : Row} (fe : Feasible y) (i : Fin 6) : y i ≤ 2 := by
  obtain ⟨a,h0,h1,h2,h3⟩ := fe
  have A := (a 0 (by decide)).2
  have B := (a 1 (by decide)).2
  have C := (a 2 (by decide)).2
  by_cases h : i.val < 4
  · linarith [(a i h).2]
  have e : i=4 ∨ i=5 := by omega
  rcases e with rfl|rfl <;> linarith [h0.2,h1.2]
namespace Box
lemma lvP (k : Layer) : Has (lv (num k)) (price k) := level_price k ▸ lvH (num k)
lemma no_star {y : Row} (h : Candidate 2 y) (hy : y ≠ star) :
    H 5.15 (price .two) (ref 4.47 5.34) y < 3.64 := by
  have hu := range2 (cand_ok h).1
  rcases h with ⟨i,e,rfl⟩ | ⟨i,j,a,b,rfl⟩
  · exact False.elim (hy ((congrArg pt (key2 i e)).trans star_eq))
  have r : testH (lv 2) (crossB i j 2) 5150 4470 5340 3640 = true := fromX nc a b
  apply evalH (lvP .two) (interp a b) hu r <;> norm_num
lemma star_t : H 5.15 (price .two) (ref 4.75 4.94) star < 3.378 := by
  rw [← star_eq]
  have r : testH (lv 2) (ptB 5) 5150 4750 4940 3378 = true := sc
  apply evalH (lvP .two) (vtx 5) (range2 (feasibleV 5)) r <;> norm_num
lemma certified (k : Layer) {y : Row} (h : Candidate (num k) y) : Certified k y := by
  obtain ⟨r,hy,ht⟩ := fromC (cv k) (cx k) h
  obtain ⟨fe,he⟩ := cand_ok h
  rw [level_price] at he
  have rg (i) := bounds_of_faces fe i
  simp only [he] at rg
  have hu := range2 fe
  have hc := lvP k
  unfold base at ht
  rw [Bool.and_eq_true] at ht
  refine ⟨he,rg,mom_ok hc hy ht.1,?_,?_,?_,?_,?_,?_⟩
  · cases k <;> simp only [Bool.and_eq_true] at ht <;> unfold atOne
    · apply evalH hc hy hu ht.2.1.1.1 <;> norm_num
    · apply evalH hc hy hu ht.2.1.1 <;> norm_num
    · apply evalH hc hy hu ht.2.1.1 <;> norm_num
  · cases k <;> simp only [Bool.and_eq_true] at ht <;> unfold atHalf
    · apply evalH hc hy hu ht.2.1.1.2 <;> norm_num
    · apply evalH hc hy hu ht.2.1.2 <;> norm_num
    · apply evalH hc hy hu ht.2.1.2 <;> norm_num
  · cases k <;> simp only [Bool.and_eq_true] at ht <;> simp only [atEnd]
    · apply evalH hc hy hu ht.2.1.2 <;> norm_num
    · apply evalH hc hy hu ht.2.2 <;> norm_num
    · apply evalH hc hy hu ht.2.2 <;> norm_num
  · rintro rfl; exact no_star h
  · rintro rfl rfl; exact star_t
  · rintro rfl
    simp only [Bool.and_eq_true] at ht
    apply evalH hc hy hu ht.2.2 <;> norm_num
end Box
def best (m : ℕ) (x : ℝ) := max (M (αm m) x) (S (αm m) (βm m) x)
theorem middle_complete {m : ℕ} [NeZero m] (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x)
    (k : Layer) {Y : Rows m} (hc : ∀ j, Candidate (num k) (row Y j)) :
    N Y (level (num k)) x < best m x := by
  rw [level_price]
  exact exclude_middle hm (fun j => Box.certified k (hc j)) hx
end Square
end
end

/- Heddon/Hull.lean -/
section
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
end
end

/- Heddon/Penalty.lean -/
section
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
end
end

/- Heddon/Select.lean -/
section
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
end
end

/- Heddon/Ends.lean -/
section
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
end
end

/- Heddon/Matches.lean -/
section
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
end
end

/- Heddon/Family.lean -/
section
open Real Finset
noncomputable section
namespace Square
variable {m : ℕ}
def bit (a : Bool) : ℝ := if a then 1 else 0
def cnt (a : Fin m → Bool) := ∑ j, (if a j then 1 else 0 : ℕ)
def edge (a b : Bool) := six (bit a) (bit b) (1-bit a) (1-bit b)
    (bit (a ^^ b)) (1-bit (a ^^ b))
def pair (a : Bool) := six 1 1 1 1 (2*bit a) (2*(1-bit a))
def edges (a b : Fin m → Bool) : Rows m := fun i j => edge (a j) (b j) i
def pairs (a : Fin m → Bool) : Rows m := fun i j => pair (a j) i
def diffB (a b : Fin m → Bool) := fun j => a j ^^ b j
lemma edgeV (a b : Bool) : Pure 1 (edge a b) := by
  cases a <;> cases b
  · refine ⟨3,rfl,?_⟩; rw [showV]; change _ = six 0 0 1 1 0 1; norm_num [edge,bit]
  · refine ⟨2,rfl,?_⟩; rw [showV]; change _ = six 0 1 1 0 1 0; norm_num [edge,bit]
  · refine ⟨4,rfl,?_⟩; rw [showV]; change _ = six 1 0 0 1 1 0; norm_num [edge,bit]
  · refine ⟨1,rfl,?_⟩; rw [showV]; change _ = six 1 1 0 0 0 1; norm_num [edge,bit]
lemma pairV (a : Bool) : Pure 5 (pair a) := by
  cases a
  · refine ⟨13,rfl,?_⟩; rw [showV]; change _ = six 1 1 1 1 0 2; norm_num [pair,bit]
  · refine ⟨12,rfl,?_⟩; rw [showV]; change _ = six 1 1 1 1 2 0; norm_num [pair,bit]
lemma asEdges {Y : Rows m} (h : InFamily 1 Y) : ∃ a b, Y = edges a b := by
  have p (j) : ∃ a b, row Y j = edge a b := by
    obtain ⟨i,hi,e⟩ := h j
    have o : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert hi; fin_cases i <;> decide
    rw [e,showV]
    rcases o with rfl|rfl|rfl|rfl
    · refine ⟨true,true,?_⟩; change six 1 1 0 0 0 1 = _; norm_num [edge,bit]
    · refine ⟨false,true,?_⟩; change six 0 1 1 0 1 0 = _; norm_num [edge,bit]
    · refine ⟨false,false,?_⟩; change six 0 0 1 1 0 1 = _; norm_num [edge,bit]
    · refine ⟨true,false,?_⟩; change six 1 0 0 1 1 0 = _; norm_num [edge,bit]
  choose a b e using p; exact ⟨a,b,by funext i j; exact congrFun (e j) i⟩
lemma asPairs {Y : Rows m} (h : InFamily 5 Y) : ∃ a, Y = pairs a := by
  have p (j) : ∃ a, row Y j = pair a := by
    obtain ⟨i,hi,e⟩ := h j
    have o : i=12 ∨ i=13 := by revert hi; fin_cases i <;> decide
    rw [e,showV]
    rcases o with rfl|rfl
    · refine ⟨true,?_⟩; change six 1 1 1 1 2 0 = _; norm_num [pair,bit]
    · refine ⟨false,?_⟩; change six 1 1 1 1 0 2 = _; norm_num [pair,bit]
  choose a e using p; exact ⟨a,by funext i j; exact congrFun (e j) i⟩
lemma cnt_le (a : Fin m → Bool) : cnt a ≤ m := by
  calc
    _ ≤ ∑ _ : Fin m, (1:ℕ) := sum_le_sum fun i _ => by split <;> decide
    _ = m := by simp
lemma countEven (a b : Fin m → Bool) : Even (cnt a + cnt b + cnt (diffB a b)) := by
  refine ⟨∑ j, (if a j || b j then 1 else 0 : ℕ),?_⟩
  unfold cnt diffB
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  cases ha : a i <;> cases hb : b i <;> simp
variable [NeZero m]
lemma lm_const (m : ℕ) [NeZero m] (x : ℝ) : logMean (m:=m) (fun _ => x) = x := by
  simp [logMean,Z,log_mul (mp m).ne' (exp_pos _).ne']
lemma paired (a : Fin m → Bool) (x : ℝ) :
    logMean (fun j => x*bit (a j))+logMean (fun j => x*(1-bit (a j))) =
      x+J (coeff m (cnt a)) (x/2) := by
  have dp := exp_pos x
  have n := mp m
  have q : (∑ i, bit (a i)) = cnt a := by simp [cnt,bit]
  let f := fun j => x*bit (a j)
  let g := fun j => x*(1-bit (a j))
  have A : Z f = (m:ℝ)+cnt a*(exp x-1) := by
    calc
      _ = ∑ i, (1+bit (a i)*(exp x-1)) := by
        apply sum_congr rfl; intro i _; unfold f; cases h : a i <;> simp [bit]
      _ = _ := by rw [sum_add_distrib,← sum_mul,q];simp
  have B : Z g = (m:ℝ)*exp x-cnt a*(exp x-1) := by
    calc
      _ = ∑ i, (exp x-bit (a i)*(exp x-1)) := by
        apply sum_congr rfl; intro i _; unfold g; cases h : a i <;> simp [bit]
      _ = _ := by rw [sum_sub_distrib,← sum_mul,q];simp
  have idn : Z f*Z g/(m:ℝ)^2 /exp x =
      1+coeff m (cnt a)*(exp x-1)^2/exp x := by
    rw [A,B,coeff]; field_simp;ring
  rw [J_original,show 2*(x/2)=x by ring,← idn,log_div (by have := Zpos f; have := Zpos g;positivity) dp.ne',
    log_div (mul_pos (Zpos f) (Zpos g)).ne' (by positivity),log_mul (Zpos f).ne' (Zpos g).ne',
    log_pow,log_exp]
  change logMean f + logMean g = _
  unfold logMean; norm_num;ring
lemma edgesN (a b : Fin m → Bool) (x : ℝ) :
    N (edges a b) (level 1) x = s*J (coeff m (cnt a)) (x/2) +
      s*J (coeff m (cnt b)) (x/2)+t*J (coeff m (cnt (diffB a b))) (x/2) := by
  rw [price1,N,agg,cost6]
  have e := paired (diffB a b) x
  unfold diffB at *
  norm_num [edges,edge,six]
  linarith only [congrArg (s*·) (paired a x),congrArg (s*·) (paired b x),
    congrArg (t*·) e,show (2*s+t)*x=x by unfold s;ring]
lemma pairsN (a : Fin m → Bool) (x : ℝ) : N (pairs a) (level 5) x = M (coeff m (cnt a)) x := by
  rw [price5,N,agg,cost6,M]
  have e := paired a (2*x)
  rw [show 2*x/2=x by ring] at e
  norm_num [pairs,pair,six,lm_const,←mul_assoc]
  simp only [mul_comm x (2:ℝ)]
  linarith only [congrArg (t*·) e,show (2*s+t)*x=x by unfold s;ring]
end Square
end
end

/- Heddon/Optimal.lean -/
section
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
end
end

/- Heddon/Reduce.lean -/
section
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
end
end

/- Heddon/Witness.lean -/
section
open Real Finset
noncomputable section
namespace Square
variable {m : ℕ}
def initialBits (m k : ℕ) := fun i : Fin m => decide (i.val < k)
def block (m a b : ℕ) := fun i : Fin m => decide (a ≤ i.val ∧ i.val < b)
lemma initialBits_size {k : ℕ} (h : k < m) : cnt (initialBits m k) = k := by
  unfold cnt initialBits
  simp only [decide_eq_true_eq, sum_boole]
  have e : univ.filter (fun i : Fin m => i.val < k) = Iio (⟨k,h⟩ : Fin m) := by
    ext i; rw [mem_filter,mem_Iio,and_iff_right (mem_univ _)]; rfl
  rw [e,Fin.card_Iio]; rfl
lemma block_size {a b : ℕ} (ha : a ≤ b) (hb : b < m) :
    cnt (block m a b)+a=b := by
  have e : cnt (block m a b) + cnt (initialBits m a) = cnt (initialBits m b) := by
    unfold cnt block initialBits; rw [←sum_add_distrib]
    apply sum_congr rfl; intro i _; simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rwa [initialBits_size (ha.trans_lt hb),initialBits_size hb] at e
lemma xor_size {a k b : ℕ} (ha : a ≤ k) (hk : k ≤ b) (hb : b < m) :
    cnt (diffB (initialBits m k) (block m a b)) + k = a + b := by
  have e : cnt (diffB (initialBits m k) (block m a b)) + cnt (initialBits m k) =
      cnt (initialBits m a) + cnt (initialBits m b) := by
    unfold cnt diffB block initialBits; rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl; intro i _
    by_cases h : i.val < a
    · simp [h, h.trans_le ha, h.trans_le (ha.trans hk),not_le.mpr h]
    by_cases g : i.val < k
    · simp [h,g,g.trans_le hk,not_lt.mp h]
    by_cases l : i.val < b <;> simp [h,g,l,not_lt.mp h]
  rwa [initialBits_size (hk.trans_lt hb),initialBits_size (ha.trans_lt (hk.trans_lt hb)),initialBits_size hb] at e
theorem sideWitness (hm : 3 ≤ m) : ∃ a b : Fin m → Bool,
    OptimalSide m (cnt a) (cnt b) (cnt (diffB a b)) := by
  let k := if m%4=2 then m/2-1 else m/2
  let l := (k+1)/2
  have a : l ≤ k := by unfold l; omega
  have b : k ≤ l+m/2 := by unfold k l;unfold k;split <;>omega
  have c : l+m/2 < m := by unfold l k;split <;>omega
  refine ⟨initialBits m k,block m l (l+m/2),?_⟩
  have z := xor_size a b c
  rw [initialBits_size (b.trans_lt c),show cnt (block m l (l+m/2)) = m/2 by
    have := block_size (a.trans b) c;omega]
  unfold OptimalSide Next Balanced
  split <;> unfold l k at * <;> split_ifs at * <;> omega
theorem pairWitness (hm : 3 ≤ m) : ∃ a : Fin m → Bool, Balanced m (cnt a) := by
  refine ⟨initialBits m (m/2),?_⟩
  rw [initialBits_size (by omega : m/2 < m)]; unfold Balanced;omega
end Square
end
end

/- Heddon/Layers.lean -/
section
open Real Finset
noncomputable section
namespace Square
variable {m : ℕ}
def Won (Y : Rows m) (x : ℝ) : Prop :=
    (∃ a, Y=pairs a ∧ Balanced m (cnt a) ∧ M (αm m) x = best m x) ∨
    (∃ a b, Y=edges a b ∧ OptimalSide m (cnt a) (cnt b) (cnt (diffB a b)) ∧
      S (αm m) (βm m) x = best m x)
variable [NeZero m]
omit [NeZero m] in
lemma best_pos (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x) : 0 < best m x := by
  apply lt_of_lt_of_le _ (le_max_left _ _)
  apply mul_pos tp
  have ha : 0 < αm m := by linarith [(counts hm).lower]
  have h := sinh_pos_iff.mpr hx
  apply log_pos; linarith [mul_pos ha (sq_pos_of_pos h)]
lemma constantN {Y : Rows m} {y : Row} (h : ∀ j, row Y j=y) (x : ℝ) :
    N Y (cost y) x = 0 := by
  have q : Y = fun i _ => y i := by funext i j;exact congrFun (h j) i
  rw [q,N,agg,cost6,cost6]
  simp only [lm_const];ring
lemma finish_part {a b c : ℝ} {P : Prop} (h : Sharp a b P) (hb : b ≤ c)
    (ha : c ≤ a) : a = c ∧ P ∧ b = c :=
  ⟨le_antisymm (h.1.trans hb) ha,h.2.mp (le_antisymm h.1 (hb.trans ha)),le_antisymm hb (ha.trans h.1)⟩
lemma layer_finish (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x) {k : K} {Y : Rows m}
    (h : ∀ j, Candidate k (row Y j)) (g : best m x ≤ N Y (level k) x) :
    N Y (level k) x = best m x ∧ Won Y x ∧ (k=1 ∨ k=5) := by
  have p := best_pos hm hx
  have e : k = 0 ∨ k = 1 ∨ k=num .two ∨ k=num .three ∨ k=num .four ∨ k=5 ∨ k=6 := by
    fin_cases k <;> decide
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have H (j) : row Y j=pt 0 := by
      rcases h j with ⟨i,b,r⟩ | ⟨i,_,b,_⟩
      · exact r.trans (congrArg pt (key0 i b))
      exact False.elim ((show ∀ i : K, ¬ (i < 0) by decide) _ b)
    exact False.elim (p.not_ge (g.trans_eq (constantN H x)))
  · have q : InFamily 1 Y := by by_contra b;exact g.not_gt (sideMixed hm hx h b)
    obtain ⟨a,b,rfl⟩ := asEdges q
    obtain ⟨u,v,w⟩ := finish_part (sideBest hm hx a b) (le_max_right _ _) g
    exact ⟨u,Or.inr ⟨a,b,rfl,v,w⟩,Or.inl rfl⟩
  · exact False.elim (g.not_gt (middle_complete hm hx .two h))
  · exact False.elim (g.not_gt (middle_complete hm hx .three h))
  · exact False.elim (g.not_gt (middle_complete hm hx .four h))
  · have q : InFamily 5 Y := by by_contra b;exact g.not_gt (matchMixed hm hx h b)
    obtain ⟨a,rfl⟩ := asPairs q
    obtain ⟨u,v,w⟩ := finish_part (pairBest hm hx a) (le_max_left _ _) g
    exact ⟨u,Or.inl ⟨a,rfl,v,w⟩,Or.inr rfl⟩
  have H (j) : row Y j=pt 14 := by
    rcases h j with ⟨i,b,r⟩ | ⟨_,i,_,b,_⟩
    · exact r.trans (congrArg pt (key6 i b))
    exact False.elim ((show ∀ i : K, ¬ (6 < i) by decide) _ b)
  exact False.elim (p.not_ge (g.trans_eq (constantN H x)))
lemma layer_le (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x) {k : K} {Y : Rows m}
    (h : ∀ j, Candidate k (row Y j)) : N Y (level k) x ≤ best m x :=
  le_of_not_gt fun g => g.ne (layer_finish hm hx h g.le).1.symm
lemma layer_split {c : ℝ} (hc : level 0 ≤ c) (hu : c ≤ level 6) :
    (∃ i, c=level i) ∨ ∃ i j : K, i.val+1=j.val ∧ level i<c ∧ c<level j := by
  by_cases h : ∃ i, c=level i
  · exact Or.inl h
  have ne : ∀ i, c ≠ level i := not_exists.mp h
  let A := univ.filter fun i => level i ≤ c
  obtain ⟨i,hi,hl⟩ := exists_max_image A id ⟨0,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  have e := lt_of_le_of_ne (mem_filter.mp hi).2 (ne i).symm
  have i6 : i < 6 := level_inc.lt_iff_lt.mp (e.trans_le hu)
  have u : i.val < 6 := i6
  let j : K := ⟨i.val+1,by omega⟩
  have n : i < j := Nat.lt_succ_self i.val
  exact Or.inr ⟨i,j,rfl,e,lt_of_not_ge fun g =>
    n.not_ge (hl j (mem_filter.mpr ⟨mem_univ _,g⟩))⟩
lemma at_endpoint {i j : V} {k : K} (lo : key i ≤ k) (hi : k ≤ key j)
    (h : key i < key j) : Candidate k (cross i j (level k)) := by
  rcases lo.eq_or_lt with rfl|a
  · left; refine ⟨i,rfl,?_⟩; funext n; simp [cross]
  rcases hi.eq_or_lt with rfl|b
  · left; refine ⟨j,rfl,?_⟩
    funext n; simp [cross,div_self (sub_pos.mpr (level_inc h)).ne']
  exact Or.inr ⟨i,j,a,b,rfl⟩
lemma spread {c : ℝ} {k l : K} (adj : k.val+1=l.val) (lo : level k < c) (hi : c < level l)
    {y : Row} (hy : Cut c y) {a b : ℝ} (e : a+b=1) (g : a*level k + b*level l=c) :
    ∃ u v, Candidate k u ∧ Candidate l v ∧ ∀ n, y n = a*u n + b*v n := by
  have L (i : V) (h : level (key i) ≤ c) : key i ≤ k := by
    have h' : (key i).val < l.val := level_inc.lt_iff_lt.mp (h.trans_lt hi)
    exact show (key i).val ≤ k.val by omega
  have U (j : V) (h : c ≤ level (key j)) : l ≤ key j := by
    have h' : k.val < (key j).val := level_inc.lt_iff_lt.mp (lo.trans_le h)
    exact show l.val ≤ (key j).val by omega
  rcases hy with ⟨i,hi',_⟩|⟨i,j,li,uj,rfl⟩
  · exact False.elim ((hi' ▸ lo : level k < level (key i)).not_ge (level_inc.monotone (L i hi'.le)))
  have kl := level_inc.lt_iff_lt.mp (lo.trans hi)
  have ij := level_inc.lt_iff_lt.mp (li.trans uj)
  refine ⟨_,_,at_endpoint (L i li.le) (kl.le.trans (U j uj.le)) ij,
    at_endpoint ((L i li.le).trans kl.le) (U j uj.le) ij,?_⟩
  intro n
  rw [←g]; unfold cross
  rw [show b=1-a by linarith];ring
lemma inside_gap {x c : ℝ} {k l : K} (hm : 3 ≤ m) (hx : 0 < x)
    (adj : k.val+1=l.val) (lo : level k < c) (hi : c < level l)
    {Y : Rows m} (h : ∀ j, Cut c (row Y j)) : N Y c x < best m x := by
  let b := (c-level k)/(level l-level k)
  have dp := sub_pos.mpr (lo.trans hi)
  have hp : 0 < b := div_pos (sub_pos.mpr lo) dp
  have hp' : 0 < 1-b := sub_pos.mpr ((div_lt_iff₀ dp).mpr (by linarith))
  have eq : (1-b)*level k + b*level l=c := by unfold b;field_simp;ring
  have w : 1-b+b=1 := by ring
  choose u v h1 h2 he using fun j => spread adj lo hi (h j) w eq
  let U : Rows m := fun i j => u j i
  let V' : Rows m := fun i j => v j i
  have l1 := layer_le (Y:=U) hm hx h1
  have l2 := layer_le (Y:=V') hm hx h2
  have st : N U (level k) x < best m x ∨ N V' (level l) x < best m x := by
    by_contra! t
    have t1 := (layer_finish (Y:=U) hm hx h1 t.1).2.2
    have t2 := (layer_finish (Y:=V') hm hx h2 t.2).2.2
    rcases t1 with rfl|rfl <;> rcases t2 with rfl|rfl <;> contradiction
  have T := exclude_gap U V' hp' hp w l1 l2 st
  have P : Y = fun i j => (1-b)*U i j+b*V' i j := by funext i j; exact he j i
  rwa [P,←eq]
end Square
end
end

/- Heddon/GlobalResult.lean -/
section
/-! Global optimization and the converse equality conditions on the normalized polytope. -/
open Real Finset
noncomputable section
namespace Square
variable {m : ℕ} [NeZero m]
def peak (Y : Rows m) := univ.sup' univ_nonempty (fun j => cost (row Y j))
def Valid (Y : Rows m) := ∀ j, Feasible (row Y j)
lemma peak_at (Y : Rows m) : ∃ j, peak Y = cost (row Y j) := by
  obtain ⟨i,_,e⟩ := exists_mem_eq_sup' (univ_nonempty (α:=Fin m)) (fun j => cost (row Y j))
  exact ⟨i,e⟩
lemma peak_le (Y : Rows m) (j : Fin m) : cost (row Y j) ≤ peak Y :=
  le_sup' (fun n => cost (row Y n)) (mem_univ j)
lemma family_valid {k : K} {Y : Rows m} (h : InFamily k Y) :
    Valid Y ∧ peak Y=level k := by
  have g (j) := cand_ok (show Candidate k (row Y j) from Or.inl (h j))
  obtain ⟨i,e⟩ := peak_at Y
  exact ⟨fun j => (g j).1,e.trans (g i).2⟩
lemma cut_finish (hm : 3 ≤ m) {x c : ℝ} (hx : 0 < x) (hc : level 0 ≤ c)
    (hu : c ≤ level 6) {Y : Rows m} (h : ∀ j, Cut c (row Y j))
    (g : best m x ≤ N Y c x) : N Y c x=best m x ∧ Won Y x := by
  rcases layer_split hc hu with ⟨k,rfl⟩|⟨i,j,a,l,u⟩
  · have b := layer_finish hm hx (fun j => exact_cut.mp (h j)) g
    exact ⟨b.1,b.2.1⟩
  exact False.elim (g.not_gt (inside_gap hm hx a l u h))
theorem upper (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x)
    {Y : Rows m} (f : Valid Y) (g : best m x ≤ N Y (peak Y) x) :
    N Y (peak Y) x=best m x ∧ Won Y x := by
  obtain ⟨j,e⟩ := peak_at Y
  have hc := (costZero (f j)).trans_eq e.symm
  have hu := e.trans_le (costTop (f j))
  have r : Ready Y (peak Y) := fun j => ⟨f j,peak_le Y j⟩
  obtain ⟨Z,_,h,l⟩ := reduce_rows hm hx hu r univ
  have b := cut_finish hm hx hc hu (Y:=Z) (fun j => h j (mem_univ j))
  rcases l with rfl|l
  · exact b g
  exact False.elim ((g.trans_lt l).ne (b (g.trans l.le)).1.symm)
theorem realized (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x) {Y : Rows m} (W : Won Y x) :
    Valid Y ∧ N Y (peak Y) x = best m x := by
  rcases W with ⟨a,rfl,e,g⟩|⟨a,b,rfl,e,g⟩
  · have f := family_valid (Y:=pairs a) (k:=5) (fun j => pairV (a j))
    exact ⟨f.1,by rw [f.2,(pairBest hm hx a).2.mpr e,g]⟩
  have f := family_valid (Y:=edges a b) (k:=1) (fun j => edgeV (a j) (b j))
  exact ⟨f.1,by rw [f.2,(sideBest hm hx a b).2.mpr e,g]⟩
theorem normalized_sharp (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x) {Y : Rows m} (f : Valid Y) :
    Sharp (N Y (peak Y) x) (best m x) (Won Y x) := by
  exact ⟨le_of_not_gt (fun g => g.ne (upper hm hx f g.le).1.symm),
    fun e => (upper hm hx f e.ge).2,fun h => (realized hm hx h).2⟩
omit [NeZero m] in
theorem attained (hm : 3 ≤ m) (x : ℝ) : ∃ Y : Rows m, Won Y x := by
  rcases le_total (M (αm m) x) (S (αm m) (βm m) x) with g|g
  · obtain ⟨a,b,e⟩ := sideWitness hm
    exact ⟨edges a b,Or.inr ⟨a,b,rfl,e,(max_eq_right g).symm⟩⟩
  obtain ⟨a,e⟩ := pairWitness hm
  exact ⟨pairs a,Or.inl ⟨a,rfl,e,(max_eq_left g).symm⟩⟩
end Square
end
end

/- Heddon.lean -/
section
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
end
