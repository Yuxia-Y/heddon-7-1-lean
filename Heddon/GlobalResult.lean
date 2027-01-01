import Heddon.Layers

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
