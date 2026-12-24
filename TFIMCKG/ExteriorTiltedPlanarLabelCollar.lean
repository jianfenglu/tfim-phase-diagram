module
public import TFIMCKG.ExteriorTiltedPlanarShell
public import TFIMCKG.ExteriorTiltedTrimmedPath

/-! Physical cut-label counting in the planar tilted interpolation.
Boundary-charged active labels admit an actual interior endpoint in a
thin graph annulus. Bounding shells, rather than a whole collar ball,
is what gives the factor R*L in the manuscript Grönwall estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
variable {L : ℕ}

def exteriorTiltLabelsMeeting (b : Boundary) (W : Finset (Site L)) : Finset (CutTermLabel L b) :=
  Finset.univ.filter fun j=>∃x∈W,x∈cutTermSupport j

theorem exterior_tilt_labels_meeting_card (b : Boundary) (W : Finset (Site L)) :
    (exteriorTiltLabelsMeeting b W).card≤5*W.card := by
  let F (x : Site L) := (Finset.univ : Finset (CutTermLabel L b)).filter fun j=>x∈cutTermSupport j
  have he : exteriorTiltLabelsMeeting b W=W.biUnion F := by
    ext j
    change j∈Finset.univ.filter _ ↔ _
    simp [F,Finset.mem_biUnion]
  rw [he,mul_comm 5]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun x _=>card_cutTermLabel_incident b x)

theorem exterior_tilt_cutTerm_diameter (b : Boundary) (j : CutTermLabel L b)
    (x y : Site L) (hx : x∈cutTermSupport j) (hy : y∈cutTermSupport j) :
    (tfimCutGraph L b).dist x y≤1 := by
  cases j with
  | inl z =>
    have hx' : x=z := Finset.mem_singleton.mp hx
    have hy' : y=z := Finset.mem_singleton.mp hy
    simp [hx',hy']
  | inr e =>
    have hx' : x∈e.val := hx
    have hy' : y∈e.val := hy
    obtain ⟨⟨u,v⟩,hv,he⟩ := Finset.mem_image.mp e.property
    have hv' : (tfimCutGraph L b).Adj u v := (Finset.mem_filter.mp hv).2
    rw [←he,Finset.mem_insert,Finset.mem_singleton] at hx' hy'
    rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl
    · simp
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr hv').le
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr hv'.symm).le
    · simp

def exteriorTiltBoundaryLabels (b : Boundary) (i : Site L) (ρ w : ℕ) :
    Finset (CutTermLabel L b) :=
  (exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)).filter fun j =>
    ∃k : CutTermLabel L b, k∉exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ) ∧
      ∃u∈cutTermSupport j, ∃v∈cutTermSupport k, (tfimCutGraph L b).dist u v≤w

theorem exterior_tilt_planar_boundary_labels_card (b : Boundary) (i : Site L) (ρ w : ℕ)
    (hw : w+1≤ρ) :
    (exteriorTiltBoundaryLabels b i ρ w).card≤20*(w+1)*(ρ+1) := by
  let B := spinLightConeBall b i ρ
  let A := (Finset.univ : Finset (Site L)).filter fun z =>
    ρ-(w+1)≤(tfimCutGraph L b).dist i z ∧
      (tfimCutGraph L b).dist i z<(ρ-(w+1))+(w+1)
  have hsub : exteriorTiltBoundaryLabels b i ρ w ⊆ exteriorTiltLabelsMeeting b A := by
    intro j hj
    obtain ⟨hAct,k,hk,u,hu,v,hv,hnear⟩ := Finset.mem_filter.mp hj
    obtain ⟨z,hz,hzj⟩ := (Finset.mem_filter.mp hAct).2
    have hV : ρ≤(tfimCutGraph L b).dist i v := by
      by_contra! hh
      have hvB := (mem_spinLightConeBall_iff_dist b i v ρ).mpr hh
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hvB,hv⟩)
    have hZ := (mem_spinLightConeBall_iff_dist b i z ρ).mp hz
    have hJ := exterior_tilt_cutTerm_diameter b j z u hzj hu
    have h₁ := (tfimCutGraph_reachable b i z).dist_triangle_left u
    have h₂ := (tfimCutGraph_reachable b i u).dist_triangle_left v
    have hzA : z∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hzA,hzj⟩
  have hA := exterior_tilt_tfim_annulus_card b i (ρ-(w+1)) (w+1)
  calc
    _ ≤ (exteriorTiltLabelsMeeting b A).card := Finset.card_le_card hsub
    _ ≤ 5*A.card := exterior_tilt_labels_meeting_card b A
    _ ≤ 5*(4*(w+1)*((ρ-(w+1))+(w+1)+1)) := Nat.mul_le_mul_left 5 hA
    _ = _ := by rw [Nat.sub_add_cancel hw]; ring

/-- The number of candidate frozen terms removed around a single physical
source, irrespective of system size or boundary convention. -/
theorem exterior_tilt_frozen_near_count (b : Boundary) (j : CutTermLabel L b) (w : ℕ) :
    ((Finset.univ : Finset (CutTermLabel L b)).filter fun k =>
      ∃u∈cutTermSupport j, ∃v∈cutTermSupport k, (tfimCutGraph L b).dist u v≤w).card
      ≤10*(2*(w+1)+1)^2 := by
  let A := (cutTermSupport j).biUnion (fun u=>spinLightConeBall b u (w+1))
  have hsub : ((Finset.univ : Finset (CutTermLabel L b)).filter fun k =>
      ∃u∈cutTermSupport j, ∃v∈cutTermSupport k, (tfimCutGraph L b).dist u v≤w)
      ⊆ exteriorTiltLabelsMeeting b A := by
    intro k hk
    obtain ⟨u,hu,v,hv,hge⟩ := (Finset.mem_filter.mp hk).2
    have hA : v∈A := Finset.mem_biUnion.mpr ⟨u,hu,
      (mem_spinLightConeBall_iff_dist b u v (w+1)).mpr (by omega)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hA,hv⟩
  have hA : A.card≤(cutTermSupport j).card*(2*(w+1)+1)^2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun u _=>card_spinLightConeBall_le_square b u (w+1))
  calc
    _ ≤ (exteriorTiltLabelsMeeting b A).card := Finset.card_le_card hsub
    _ ≤ 5*A.card := exterior_tilt_labels_meeting_card b A
    _ ≤ 5*((cutTermSupport j).card*(2*(w+1)+1)^2) := Nat.mul_le_mul_left 5 hA
    _ ≤ 5*(2*(2*(w+1)+1)^2) := Nat.mul_le_mul_left 5
        (Nat.mul_le_mul_right _ (card_cutTermSupport_le_two j))
    _ = _ := by ring

end TFIMCKG
