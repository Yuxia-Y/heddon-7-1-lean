import Heddon.Matches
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
