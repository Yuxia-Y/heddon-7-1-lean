import Heddon.Menu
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
