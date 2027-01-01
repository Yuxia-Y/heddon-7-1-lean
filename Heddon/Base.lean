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
