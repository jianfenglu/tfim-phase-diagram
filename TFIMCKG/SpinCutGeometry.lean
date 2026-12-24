module
public import TFIMCKG.SpinCutNorms
public import Mathlib.Data.Finset.Sum
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite degree of the actual square and periodic interaction graph. -/
@[expose] public noncomputable section

namespace TFIMCKG

private def cutNext {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def cutPrev {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.val + L - 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem cutPrev_val {L : ℕ} (i : Fin L) :
    (cutPrev i).val = if i.val = 0 then L-1 else i.val-1 := by
  have hp : 0 < L := Nat.zero_lt_of_lt i.isLt
  by_cases h : i.val = 0
  · simp [cutPrev, h, Nat.mod_eq_of_lt (show L-1 < L by omega)]
  · have he : i.val + L - 1 = (i.val - 1)+L := by omega
    simp [cutPrev, h, he, Nat.mod_eq_of_lt (show i.val - 1 < L by omega)]

private theorem cutNext_val {L : ℕ} (i : Fin L) :
    (cutNext i).val = if i.val+1 = L then 0 else i.val+1 := by
  by_cases h : i.val+1 = L
  · simp [cutNext, h]
  · simp [cutNext, h, Nat.mod_eq_of_lt (show i.val+1 < L by omega)]

private theorem coordinateNeighbor_cut_cases {L : ℕ} {i j : Fin L} (b : Boundary)
    (h : coordinateNeighbor b i j = true) : j = cutNext i ∨ j = cutPrev i := by
  cases b
  · simp only [coordinateNeighbor, decide_eq_true_eq] at h
    rcases h with h | h
    · left
      apply Fin.ext
      rw [cutNext_val, ite_eq_right (show i.val+1 ≠ L by omega)]
      omega
    · right
      apply Fin.ext
      rw [cutPrev_val, ite_eq_right (show i.val ≠ 0 by omega)]
      omega
  · simp only [coordinateNeighbor, decide_eq_true_eq] at h
    rcases h with h | h
    · left
      exact Fin.ext h.symm
    · right
      apply Fin.ext
      change (cutNext j).val = i.val at h
      rw [cutNext_val] at h
      rw [cutPrev_val]
      split at h <;> split <;> omega

private theorem coordinateNeighbor_symm_cut {L : ℕ} (b : Boundary) (i j : Fin L) :
    coordinateNeighbor b i j = coordinateNeighbor b j i := by
  cases b <;> simp [coordinateNeighbor, or_comm]

theorem adjacent_symm_cut {L : ℕ} (b : Boundary) (i j : Site L) :
    adjacent b i j = adjacent b j i := by
  unfold adjacent
  rw [coordinateNeighbor_symm_cut b i.1 j.1, coordinateNeighbor_symm_cut b i.2 j.2]
  simp only [eq_comm (a := i) (b := j), ne_eq]
  simp [eq_comm]

private def cutNeighborCandidates {L : ℕ} (x : Site L) : Finset (Site L) :=
  {(cutNext x.1, x.2), (cutPrev x.1, x.2), (x.1, cutNext x.2), (x.1, cutPrev x.2)}

private theorem mem_cutNeighborCandidates_of_adjacent {L : ℕ} (b : Boundary)
    {x y : Site L} (h : adjacent b x y = true) : y ∈ cutNeighborCandidates x := by
  simp only [adjacent, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [cutNeighborCandidates, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  rcases h.2 with ⟨he, hn⟩ | ⟨he, hn⟩
  · rcases coordinateNeighbor_cut_cases b hn with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨he.symm, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨he.symm, h⟩))
  · rcases coordinateNeighbor_cut_cases b hn with h | h
    · exact Or.inl ⟨h, he.symm⟩
    · exact Or.inr (Or.inl ⟨h, he.symm⟩)

/-- Every physical lattice site is incident on at most four distinct bonds,
including the small tori where the two orientations can coincide. -/
theorem card_tfim_bonds_at_site_le_four {L : ℕ} (b : Boundary) (x : Site L) :
    ((bonds L b).filter (fun e => x ∈ e)).card ≤ 4 := by
  have hs : (bonds L b).filter (fun e => x ∈ e) ⊆
      (cutNeighborCandidates x).image (fun y => ({x, y} : Finset (Site L))) := by
    intro e he
    obtain ⟨he, hx⟩ := Finset.mem_filter.mp he
    obtain ⟨⟨i,j⟩, hj, rfl⟩ := Finset.mem_image.mp he
    have ha := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image.mpr ⟨j, mem_cutNeighborCandidates_of_adjacent b ha, rfl⟩
    · have ha' := ha
      rw [adjacent_symm_cut] at ha'
      exact Finset.mem_image.mpr ⟨i, mem_cutNeighborCandidates_of_adjacent b ha',
        Finset.pair_comm _ _⟩
  have hc : (cutNeighborCandidates x).card ≤ 4 := by
    unfold cutNeighborCandidates
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans hc)


/-- One label for each actual onsite term and each distinct geometric bond. -/
abbrev CutTermLabel (L : ℕ) (b : Boundary) :=
  Site L ⊕ {e : Finset (Site L) // e ∈ bonds L b}

/-- Static support of the labelled term of the original Hamiltonian. -/
def cutTermSupport {L : ℕ} {b : Boundary} : CutTermLabel L b → Finset (Site L)
  | .inl x => {x}
  | .inr e => e.1

/-- Matrix of the labelled term, with the original signs and norms. -/
def cutTermMatrix {L : ℕ} {b : Boundary} (K g : ℝ) : CutTermLabel L b → SpinCutMatrix (Site L)
  | .inl x => cutFieldTerm g x
  | .inr e => cutBondTerm K e.1

theorem card_cutTermSupport_le_two {L : ℕ} {b : Boundary} (j : CutTermLabel L b) :
    (cutTermSupport j).card ≤ 2 := by
  cases j with
  | inl j => simp [cutTermSupport]
  | inr j => exact (card_bond j.2).le

theorem card_cutTermLabel_incident {L : ℕ} (b : Boundary) (x : Site L) :
    ((Finset.univ : Finset (CutTermLabel L b)).filter (fun j => x ∈ cutTermSupport j)).card ≤ 5 := by
  let E : Finset {e : Finset (Site L) // e ∈ bonds L b} :=
    Finset.univ.filter fun e => x ∈ e.1
  have he : E.image Subtype.val ⊆ (bonds L b).filter (fun e => x ∈ e) := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨k.2, (Finset.mem_filter.mp hk).2⟩
  have hc : E.card ≤ 4 := by
    rw [← Finset.card_image_of_injective E Subtype.val_injective]
    exact (Finset.card_le_card he).trans (card_tfim_bonds_at_site_le_four b x)
  have hsplit :
      (Finset.univ : Finset (CutTermLabel L b)).filter (fun j => x ∈ cutTermSupport j) =
      ({x} : Finset (Site L)).disjSum E := by
    ext j
    cases j with
    | inl y =>
      rw [Finset.mem_filter, Finset.inl_mem_disjSum]
      simp only [Finset.mem_univ, true_and, cutTermSupport, Finset.mem_singleton, eq_comm]
    | inr y =>
      rw [Finset.mem_filter, Finset.inr_mem_disjSum]
      simp only [Finset.mem_univ, true_and, cutTermSupport]
      exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
        fun h => (Finset.mem_filter.mp h).2⟩
  rw [hsplit, Finset.card_disjSum, Finset.card_singleton]
  omega

/-- Any onsite or bond support meets at most ten physical terms. This
uniformly bounds both the rows and columns of the overlap graph. -/
theorem card_cutTerm_overlap_le_ten {L : ℕ} {b : Boundary} (j : CutTermLabel L b) :
    ((Finset.univ : Finset (CutTermLabel L b)).filter
      (fun i => ¬ Disjoint (cutTermSupport i) (cutTermSupport j))).card ≤ 10 := by
  let F (x : Site L) : Finset (CutTermLabel L b) :=
    Finset.univ.filter (fun i => x ∈ cutTermSupport i)
  have hs : (Finset.univ : Finset (CutTermLabel L b)).filter
      (fun i => ¬ Disjoint (cutTermSupport i) (cutTermSupport j)) ⊆
      (cutTermSupport j).biUnion F := by
    intro i hi
    have hd := (Finset.mem_filter.mp hi).2
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨x, hxi, hxj⟩ := hd
    exact Finset.mem_biUnion.mpr ⟨x, hxj, by simp [F, hxi]⟩
  calc
    _ ≤ ((cutTermSupport j).biUnion F).card := Finset.card_le_card hs
    _ ≤ ∑ x ∈ cutTermSupport j, (F x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ cutTermSupport j, 5 := Finset.sum_le_sum fun x _ => card_cutTermLabel_incident b x
    _ ≤ 10 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have h := Nat.mul_le_mul_right 5 (card_cutTermSupport_le_two j)
      exact h


/-- The actual simple graph of the manuscript, with no phantom bonds. -/
def tfimCutGraph (L : ℕ) (b : Boundary) : SimpleGraph (Site L) where
  Adj x y := adjacent b x y = true
  symm := ⟨fun {_ _} h => (adjacent_symm_cut b _ _).symm.trans h⟩
  loopless := ⟨fun x => by simp [adjacent]⟩

/-- A finite radius cap makes the graph distance usable even without
a connectivity hypothesis (and handles all degenerate lattice sizes). -/
def cutCappedDist (L : ℕ) (b : Boundary) (x y : Site L) (r : ℕ) : ℕ :=
  (min (r : ℕ∞) ((tfimCutGraph L b).edist x y)).toNat

theorem cutCappedDist_self {L : ℕ} (b : Boundary) (x : Site L) (r : ℕ) :
    cutCappedDist L b x x r = 0 := by simp [cutCappedDist]

theorem cutCappedDist_step {L : ℕ} (b : Boundary) (x y z : Site L) (r : ℕ)
    (h : (tfimCutGraph L b).Adj y z) :
    cutCappedDist L b x y r ≤ cutCappedDist L b x z r + 1 := by
  let G := tfimCutGraph L b
  let p := G.edist x y
  let q := G.edist x z
  have hpq : p ≤ q + 1 := by
    have hh : G.edist x y ≤ G.edist x z + G.edist z y := G.edist_triangle
    have hh' := SimpleGraph.edist_eq_one_iff_adj.mpr h.symm
    change G.edist z y = 1 at hh'
    rwa [hh'] at hh
  have hn : min (r : ℕ∞) p ≤ min (r : ℕ∞) q + 1 := by
    by_cases hq : q ≤ (r : ℕ∞)
    · rw [min_eq_right hq]
      exact (min_le_right _ _).trans hpq
    · rw [min_eq_left (le_of_not_ge hq)]
      exact (min_le_left _ _).trans (by simp)
  have hf : min (r : ℕ∞) q ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) (min_le_left _ _)
  have hfin : min (r : ℕ∞) q + 1 ≠ ⊤ := (ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf, by simp⟩).ne
  have hh := ENat.toNat_le_toNat hn hfin
  rw [ENat.toNat_add hf (by simp), ENat.toNat_one] at hh
  exact hh

/-- Every pair of sites in an actual term support agrees or is adjacent. -/
theorem cutTermSupport_pair_eq_or_adj {L : ℕ} {b : Boundary} (j : CutTermLabel L b)
    {y z : Site L} (hy : y ∈ cutTermSupport j) (hz : z ∈ cutTermSupport j) :
    y = z ∨ (tfimCutGraph L b).Adj y z := by
  cases j with
  | inl x =>
    have h₁ : y = x := Finset.mem_singleton.mp hy
    have h₂ : z = x := Finset.mem_singleton.mp hz
    exact Or.inl (h₁.trans h₂.symm)
  | inr e =>
    obtain ⟨⟨u,w⟩, huw, he⟩ := Finset.mem_image.mp e.2
    have ha : (tfimCutGraph L b).Adj u w := (Finset.mem_filter.mp huw).2
    change y ∈ e.1 at hy
    change z ∈ e.1 at hz
    rw [← he] at hy hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ha
    · exact Or.inr ha.symm
    · exact Or.inl rfl

theorem cutTermSupport_nonempty {L : ℕ} {b : Boundary} (j : CutTermLabel L b) :
    (cutTermSupport j).Nonempty := by
  cases j with
  | inl x => exact ⟨x, by simp [cutTermSupport]⟩
  | inr e =>
    rw [← Finset.card_pos]
    exact (card_bond e.2).symm ▸ (by norm_num : 0 < 2)

/-- Distance from the source site to the nearest point of a labelled
interaction support, capped at the cut parameter. -/
def cutTermDistance {L : ℕ} {b : Boundary} (x : Site L) (r : ℕ) (j : CutTermLabel L b) : ℕ :=
  (cutTermSupport j).inf' (cutTermSupport_nonempty j) (fun y => cutCappedDist L b x y r)

theorem cutTermDistance_zero_of_mem {L : ℕ} {b : Boundary} {x : Site L}
    (r : ℕ) {j : CutTermLabel L b} (hj : x ∈ cutTermSupport j) :
    cutTermDistance x r j = 0 := by
  have h : cutTermDistance x r j ≤ cutCappedDist L b x x r :=
    Finset.inf'_le (fun y => cutCappedDist L b x y r) hj
  rw [cutCappedDist_self] at h
  exact Nat.eq_zero_of_le_zero h

theorem cutTermDistance_step {L : ℕ} {b : Boundary} (x : Site L) (r : ℕ)
    (i j : CutTermLabel L b) (h : ¬ Disjoint (cutTermSupport i) (cutTermSupport j)) :
    cutTermDistance x r i ≤ cutTermDistance x r j + 1 := by
  obtain ⟨y, hyi, hyj⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨z, hzj, hz⟩ := Finset.exists_mem_eq_inf' (cutTermSupport_nonempty j)
    (fun y => cutCappedDist L b x y r)
  have hi : cutTermDistance x r i ≤ cutCappedDist L b x y r :=
    Finset.inf'_le (fun y => cutCappedDist L b x y r) hyi
  have hd : cutTermDistance x r j = cutCappedDist L b x z r := hz
  rw [hd]
  rcases cutTermSupport_pair_eq_or_adj j hyj hzj with h | h
  · subst z
    omega
  · exact hi.trans (cutCappedDist_step b x y z r h)


/-- Physical free/periodic graph ball of integer radius strictly less than
`r`. No assumption is made that the ball avoids wrapping. -/
def spinLightConeBall {L : ℕ} (b : Boundary) (x : Site L) (r : ℕ) : Finset (Site L) :=
  Finset.univ.filter fun y => cutCappedDist L b x y r < r

theorem mem_spinLightConeBall_center {L : ℕ} (b : Boundary) (x : Site L)
    {r : ℕ} (hr : 0 < r) : x ∈ spinLightConeBall b x r :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [cutCappedDist_self] using hr⟩

theorem cutCappedDist_le_cap {L : ℕ} (b : Boundary) (x y : Site L) (r : ℕ) :
    cutCappedDist L b x y r ≤ r :=
  ENat.toNat_le_of_le_natCast (min_le_left _ _)

theorem cutTermDistance_ge_crossing {L : ℕ} (b : Boundary) (x : Site L) (r : ℕ)
    {e : Finset (Site L)} (he : e ∈ bonds L b)
    (hcross : e ∈ spinCrossingBonds (bonds L b) (spinLightConeBall b x r)) :
    r ≤ cutTermDistance x r (Sum.inr ⟨e, he⟩ : CutTermLabel L b) + 1 := by
  let j : CutTermLabel L b := Sum.inr ⟨e, he⟩
  have hnot : ¬ e ⊆ spinLightConeBall b x r :=
    (Finset.mem_filter.mp ((Finset.mem_filter.mp hcross).1)).2
  have hO : ∃ y ∈ e, y ∉ spinLightConeBall b x r := by
    by_contra! h
    exact hnot h
  obtain ⟨y, hy, hys⟩ := hO
  have hdist : r ≤ cutCappedDist L b x y r := by
    apply le_of_not_gt
    intro h
    exact hys (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_eq_inf' (cutTermSupport_nonempty j)
    (fun y => cutCappedDist L b x y r)
  change r ≤ cutTermDistance x r j + 1
  have hj : cutTermDistance x r j = cutCappedDist L b x z r := hz'
  rw [hj]
  have hysupp : y ∈ cutTermSupport j := hy
  rcases cutTermSupport_pair_eq_or_adj j hysupp hz with h | h
  · subst z
    omega
  · exact hdist.trans (cutCappedDist_step b x y z r h)

end TFIMCKG
