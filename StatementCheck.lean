import Heddon

/-!
A check on the statement in the paper's row-major convention.
This separate file spells out the objective, eight bounds, four triangle pairs
and family comparison, then transfers the maximum by transposition.
-/
open Real
noncomputable section
namespace Paper
abbrev Tuple (m : ℕ) := Fin m → Fin 6 → ℝ
variable {m : ℕ}
def S (v : Fin 6 → ℝ) :=
  (1-√2/2)*(v 0+v 1+v 2+v 3)+(√2-1)*(v 4+v 5)
def G (X : Tuple m) :=
  S (fun i => log (∑ j, exp (X j i))) - sSup {v | ∃ j, S (X j)=v}
def Feas (d : ℝ) (X : Tuple m) := ∀ j,
  (X j 0 ∈ Set.Icc 0 (log d) ∧ X j 1 ∈ Set.Icc 0 (log d) ∧
   X j 2 ∈ Set.Icc 0 (log d) ∧ X j 3 ∈ Set.Icc 0 (log d)) ∧
   (|X j 0-X j 1| ≤ X j 4 ∧ X j 4 ≤ X j 0+X j 1) ∧
   (|X j 2-X j 3| ≤ X j 4 ∧ X j 4 ≤ X j 2+X j 3) ∧
   (|X j 1-X j 2| ≤ X j 5 ∧ X j 5 ≤ X j 1+X j 2) ∧
   (|X j 3-X j 0| ≤ X j 5 ∧ X j 5 ≤ X j 3+X j 0)
def tr (X : Tuple m) : Square.Rows m := fun i j => X j i
lemma se : S = Square.C := by
  funext u; unfold S Square.C Square.s Square.t;ring
lemma ge (X : Tuple m) : G X = Square.Gm (tr X) := by
  unfold G;rw [se];rfl
lemma fe (X : Tuple m) (d : ℝ) : Feas d X ↔ tr X ∈ Square.Domain m d := by
  apply forall_congr';intro j
  have h : (∀ i : Fin 6, i.val < 4 → 0 ≤ X j i ∧ X j i ≤ log d) ↔
      (X j 0 ∈ Set.Icc 0 (log d) ∧ X j 1 ∈ Set.Icc 0 (log d) ∧
       X j 2 ∈ Set.Icc 0 (log d) ∧ X j 3 ∈ Set.Icc 0 (log d)) := by
    constructor
    · intro a;exact ⟨a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide)⟩
    rintro ⟨a,b,c,e⟩ i hi
    fin_cases i <;> first | exact a | exact b | exact c | exact e | contradiction
  simp only [Square.Face,tr,h]
  tauto

theorem row_major (m : ℕ) (d : ℝ) (hm : 3 ≤ m) (hd : 1 < d) :
    let J := fun (D : ℝ) (k : ℕ) =>
      log (1+((k:ℝ)*((m:ℝ)-k)/(m:ℝ)^2)*((D-1)^2/D))
    let h := m/2
    let s := 1-√2/2
    IsGreatest {v : ℝ | ∃ X : Tuple m, Feas d X ∧ G X = v}
      (2*log (m:ℝ) + max ((√2-1)*J (d^2) h)
        (if m%4=2 then s*J d (h-1)+(1-s)*J d h else J d h)) := by
  have e : {v : ℝ | ∃ X : Tuple m, Feas d X ∧ G X = v} =
      Square.Gm '' Square.Domain m d := by
    ext v
    constructor
    · rintro ⟨X,g,rfl⟩
      exact ⟨tr X,(fe X d).mp g,(ge X).symm⟩
    rintro ⟨Y,g,rfl⟩
    exact ⟨fun j i => Y i j,(fe _ d).mpr g,ge _⟩
  dsimp only
  rw [e,show 1-√2/2 = Square.s by unfold Square.s Square.t;ring]
  exact Square.heddon_7_1 m d hm hd
end Paper
end
#print axioms Paper.row_major
#check Square.heddon_7_1
#check Square.heddon_equality
#print axioms Square.heddon_7_1
#print axioms Square.heddon_equality
