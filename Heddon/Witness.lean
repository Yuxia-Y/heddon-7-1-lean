import Heddon.Optimal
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
