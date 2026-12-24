module

public import TFIMCKG.DisorderedLatticeMetric
public import TFIMCKG.NewResults.Erasure.Row

/-! The sets Dᵣ and Bᵣ in Appendix L, L5855. Use the actual periodic or
free coordinate distances. In the free case the boundary clips each row. -/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L r : ℕ}

def rodBoxDistance (b : Boundary) (i x : Site L) : ℕ :=
  max (disorderedCoordinateDistance b i.1 x.1) (disorderedCoordinateDistance b i.2 x.2)

def rodBoxInterior (b : Boundary) (i : Site L) (r : ℕ) : Finset (Site L) :=
  Finset.univ.filter fun x => rodBoxDistance b i x < r

def rodBoxRing (b : Boundary) (i : Site L) (r : ℕ) : Finset (Site L) :=
  Finset.univ.filter fun x => rodBoxDistance b i x = r

@[simp] theorem mem_rodBoxInterior {b : Boundary} {i x : Site L} :
    x ∈ rodBoxInterior b i r ↔ rodBoxDistance b i x < r := by simp [rodBoxInterior]

@[simp] theorem mem_rodBoxRing {b : Boundary} {i x : Site L} :
    x ∈ rodBoxRing b i r ↔ rodBoxDistance b i x = r := by simp [rodBoxRing]

theorem rodBoxDistance_edge (b : Boundary) (i : Site L) {e : Finset (Site L)}
    (he : e ∈ bonds L b) {x y : Site L} (hx : x ∈ e) (hy : y ∈ e) :
    rodBoxDistance b i y ≤ rodBoxDistance b i x + 1 := by
  have h := disorderedEdge_distance_step b x e he x hx y hy
  rw [disorderedLatticeDistance_self] at h
  have h₁ := disorderedCoordinateDistance_triangle b i.1 x.1 y.1
  have h₂ := disorderedCoordinateDistance_triangle b i.2 x.2 y.2
  unfold disorderedLatticeDistance at h
  unfold rodBoxDistance
  omega

theorem rodBoxRing_separates {b : Boundary} {i : Site L} {e : Finset (Site L)}
    (he : e ∈ bonds L b) {x y : Site L} (hx : x ∈ e) (hy : y ∈ e)
    (hxin : x ∈ rodBoxInterior b i r) (hyout : y ∉ rodBoxInterior b i r) :
    y ∈ rodBoxRing b i r := by
  rw [mem_rodBoxInterior] at hxin hyout
  rw [mem_rodBoxRing]
  have h := rodBoxDistance_edge b i he hx hy
  omega

private def boxAxis (b : Boundary) (i : Fin L) (r : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun x => disorderedCoordinateDistance b i x < r

private def boxEnds (b : Boundary) (i : Fin L) (r : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun x => disorderedCoordinateDistance b i x = r

private theorem boxEnds_direction (b : Boundary) (i x : Fin L) (h : x ∈ boxEnds b i r) :
    (x.val = i.val+r ∨ x.val+L = i.val+r) ∨ (x.val+r = i.val ∨ x.val+r = i.val+L) := by
  have hx := (Finset.mem_filter.mp h).2
  cases b <;> simp only [disorderedCoordinateDistance, Nat.dist, min_def] at hx
  · omega
  · split_ifs at hx <;> omega

private theorem card_boxEnds (b : Boundary) (i : Fin L) (r : ℕ) :
    (boxEnds b i r).card ≤ 2 := by
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h
  have hx' := boxEnds_direction b i x hx
  have hy' := boxEnds_direction b i y hy
  have hz' := boxEnds_direction b i z hz
  omega

private theorem card_boxAxis (b : Boundary) (i : Fin L) (r : ℕ) :
    (boxAxis b i r).card ≤ 2*r - 1 := by
  induction r with
  | zero => simp [boxAxis]
  | succ r ih =>
    by_cases hr : r = 0
    · subst r
      have hs : boxAxis b i 1 ⊆ {i} := by
        intro x hx
        have h := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_singleton, Fin.ext_iff]
        cases b <;> simp only [disorderedCoordinateDistance, Nat.dist, min_def] at h
        · omega
        · split_ifs at h <;> omega
      exact (Finset.card_le_card hs).trans (by simp)
    have hs : boxAxis b i (r+1) ⊆ boxAxis b i r ∪ boxEnds b i r := by
      intro x hx
      simp only [boxAxis, boxEnds, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx ⊢
      omega
    have h := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have h' := card_boxEnds b i r
    omega

theorem card_rodBoxInterior_le (b : Boundary) (i : Site L) (r : ℕ) :
    (rodBoxInterior b i r).card ≤ (2*r)^2 := by
  have he : rodBoxInterior b i r = boxAxis b i.1 r ×ˢ boxAxis b i.2 r := by
    ext x
    simp [rodBoxDistance, boxAxis]
  rw [he, Finset.card_product, sq]
  exact Nat.mul_le_mul ((card_boxAxis _ _ _).trans (Nat.sub_le _ _))
    ((card_boxAxis _ _ _).trans (Nat.sub_le _ _))

/-- The two vertical sides include the corners. The horizontal sides
exclude them. Missing sites and periodic identifications only reduce the count. -/
theorem card_rodBoxRing_le (b : Boundary) (i : Site L) (hr : 0 < r) :
    (rodBoxRing b i r).card ≤ 8*r := by
  have hs : rodBoxRing b i r ⊆ (boxEnds b i.1 r ×ˢ boxAxis b i.2 (r+1)) ∪
      (boxAxis b i.1 r ×ˢ boxEnds b i.2 r) := by
    intro x hx
    simp only [mem_rodBoxRing, rodBoxDistance, Finset.mem_product, Finset.mem_union,
      boxEnds, boxAxis, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega
  refine ((Finset.card_le_card hs).trans (Finset.card_union_le _ _)).trans ?_
  rw [Finset.card_product, Finset.card_product]
  refine (Nat.add_le_add
    (Nat.mul_le_mul (card_boxEnds _ _ _) (card_boxAxis _ _ _))
    (Nat.mul_le_mul (card_boxAxis _ _ _) (card_boxEnds _ _ _))).trans ?_
  omega

private def boxActiveRows (L k : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun x => x.val = 0 ∨ x.val = k / L

private theorem card_boxActiveRows (L k : ℕ) : (boxActiveRows L k).card ≤ 2 := by
  by_contra! h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h
  simp only [boxActiveRows, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  omega

private theorem box_crossing {b : Boundary} {i : Site L} {e : Finset (Site L)}
    {k : ℕ} (he : e ∈ spinCrossingBonds (bonds L b) (rodBoxInterior b i r ∩ erasureSites L k)) :
    ∃ x ∈ e, x ∈ rodBoxRing b i r ∪ (boxActiveRows L k ×ˢ boxAxis b i.2 r) := by
  obtain ⟨he, hin⟩ := Finset.mem_filter.mp he
  obtain ⟨he, hout⟩ := Finset.mem_filter.mp he
  obtain ⟨x, hx, hxk⟩ := Finset.not_subset.mp hin
  obtain ⟨y, hy, hyk⟩ := Finset.not_subset.mp hout
  obtain ⟨hxi, hxk⟩ := Finset.mem_inter.mp (Finset.notMem_compl.mp hxk)
  by_cases hyi : y ∈ rodBoxInterior b i r
  · have hyk' : y ∉ erasureSites L k := fun h => hyk (Finset.mem_inter.mpr ⟨hyi,h⟩)
    have hr (u : Site L) : (finProdFinEquiv u).val / L = u.1.val :=
      congrArg (fun j : Site L => j.1.val) (finProdFinEquiv.symm_apply_apply u)
    have hxle : (finProdFinEquiv x).val / L ≤ k / L := Nat.div_le_div_right (mem_erasureSites.mp hxk).le
    have hyle : k / L ≤ (finProdFinEquiv y).val / L := Nat.div_le_div_right (le_of_not_gt (mt mem_erasureSites.mpr hyk'))
    rw [hr] at hxle hyle
    have h := disorderedEdge_distance_step b x e he x hx y hy
    rw [disorderedLatticeDistance_self] at h
    have hd : disorderedCoordinateDistance b x.1 y.1 ≤ 1 := (Nat.le_add_right _ _).trans h
    have hcol (u : Site L) (hu : u ∈ rodBoxInterior b i r) : u.2 ∈ boxAxis b i.2 r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (max_lt_iff.mp (mem_rodBoxInterior.mp hu)).2⟩
    by_cases hx' : x.1.val = 0 ∨ x.1.val = k / L
    · exact ⟨x, hx, Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, hcol x hxi⟩)⟩
    refine ⟨y, hy, Finset.mem_union_right _ (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩, hcol y hyi⟩)⟩
    cases b <;> simp only [disorderedCoordinateDistance, Nat.dist, min_le_iff] at hd <;> omega
  · exact ⟨y, hy, Finset.mem_union_left _ (rodBoxRing_separates he hx hy hxi hyi)⟩

/-- One linear perimeter bound for every row prefix within a square,
independent of the ambient side length. -/
theorem card_spinCrossingBonds_rodBoxInterior_le (b : Boundary) (i : Site L)
    (hr : 0 < r) (k : ℕ) :
    (spinCrossingBonds (bonds L b) (rodBoxInterior b i r ∩ erasureSites L k)).card ≤ 48*r := by
  let B := rodBoxRing b i r ∪ (boxActiveRows L k ×ˢ boxAxis b i.2 r)
  have hB : B.card ≤ 12*r := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_product]
    refine (Nat.add_le_add (card_rodBoxRing_le b i hr)
      (Nat.mul_le_mul (card_boxActiveRows L k) (card_boxAxis b i.2 r))).trans ?_
    omega
  let E := fun x : Site L => (bonds L b).filter fun e => x ∈ e
  have hsub : spinCrossingBonds (bonds L b) (rodBoxInterior b i r ∩ erasureSites L k) ⊆
      B.biUnion E := by
    intro e he
    obtain ⟨x,hx,hb⟩ := box_crossing he
    exact Finset.mem_biUnion.mpr ⟨x,hb,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,hx⟩⟩
  calc
    _ ≤ (B.biUnion E).card := Finset.card_le_card hsub
    _ ≤ B.card * 4 := Finset.card_biUnion_le_card_mul B E 4
      (fun x _ => card_tfim_bonds_at_site_le_four b x)
    _ ≤ 48*r := by omega

end TFIMCKG
