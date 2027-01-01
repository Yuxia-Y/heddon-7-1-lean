import Heddon.Reduce
import Heddon.Witness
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
