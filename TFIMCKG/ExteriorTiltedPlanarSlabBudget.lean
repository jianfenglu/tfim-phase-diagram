module
public import TFIMCKG.ExteriorTiltedPhysicalSlabMesh

/-! Explicit planar factor, with no summation over the whole volume.
The actual deleted field contributes only on the charged-label set. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ} {b : Boundary}

theorem exterior_tilt_planar_active_count (i : Site L) (ρ : ℕ) :
    (exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)).card≤20*ρ*(ρ+1) := by
  have he : spinLightConeBall b i ρ=(Finset.univ : Finset (Site L)).filter fun y=>
      0≤(tfimCutGraph L b).dist i y ∧ (tfimCutGraph L b).dist i y<0+ρ := by
    ext y
    simp [mem_spinLightConeBall_iff_dist]
  have h := exterior_tilt_tfim_annulus_card b i 0 ρ
  rw [←he,zero_add] at h
  calc
    _ ≤ 5*(spinLightConeBall b i ρ).card:= exterior_tilt_labels_meeting_card ..
    _ ≤ 5*(4*ρ*(ρ+1)) := Nat.mul_le_mul_left 5 h
    _ = _ := by ring

theorem exterior_tilted_removed_charged_budget (K g : ℝ→ℝ) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (s u v : ℝ) (hv : 0≤v)
    (hJ : j∈exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ))
    (hVar : ∀k : CutTermLabel L b,‖exteriorTiltPhysicalTerm K g k s-
      exteriorTiltPhysicalTerm K g k u‖≤v) :
    ‖exteriorTiltRemovedMatrix K g i ρ w j s u‖ ≤
      if j∈exteriorTiltBoundaryLabels b i ρ w then (10*(2*(w+1)+1)^2:ℕ)*v else 0 := by
  classical
  by_cases hC : j∈exteriorTiltBoundaryLabels b i ρ w
  · simpa only [hC,ite_true] using exterior_tilted_removed_norm K g i ρ w j s u v hv hVar
  · simp only [hC,ite_false,exterior_tilted_no_charge_no_removed K g i ρ w j s u hJ hC,
      norm_zero,le_refl]

/-- The exact deleted-matrix size improves the coefficient of the live
defect only on charged active labels. Both the far-source (6.7) bound and
the stronger near-source bound can be fed to this scalar ledger. -/
theorem exterior_tilted_slab_charge_adapter (K g : ℝ→ℝ) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (s u v y ε M r e : ℝ)
    (hv : 0≤v) (hy : 0≤y) (hM : 0≤M)
    (hJ : j∈exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ))
    (hVar : ∀k : CutTermLabel L b,‖exteriorTiltPhysicalTerm K g k s-
      exteriorTiltPhysicalTerm K g k u‖≤v)
    (h : r≤(2*ε+(2*M+1)*(exteriorTiltReinstatementCost*
        ‖exteriorTiltRemovedMatrix K g i ρ w j s u‖))*y+e) :
    r≤(2*ε+(if j∈exteriorTiltBoundaryLabels b i ρ w
      then (2*M+1)*exteriorTiltReinstatementCost*((10*(2*(w+1)+1)^2:ℕ)*v) else 0))*y+e := by
  classical
  apply h.trans
  apply add_le_add_left (mul_le_mul_of_nonneg_right (add_le_add_right _ _) hy)
  have hb := exterior_tilted_removed_charged_budget K g i ρ w j s u v hv hJ hVar
  have hp := mul_le_mul_of_nonneg_left hb
    (show 0≤(2*M+1)*exteriorTiltReinstatementCost from
      mul_nonneg (by linarith) exterior_tilt_reinstatement_cost_nonneg)
  by_cases hC : j∈exteriorTiltBoundaryLabels b i ρ w
  · simpa only [hC,ite_true,mul_assoc] using hp
  · simpa only [hC,ite_false,mul_zero,mul_assoc] using hp

theorem exterior_tilted_planar_slab_rates (i : Site L) (ρ w : ℕ) (hw : w+1≤ρ)
    (A fee e far : ℝ) (hA : 0≤A) (hf : 0≤fee) (he : 0≤e) :
    let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)
    let C := exteriorTiltBoundaryLabels b i ρ w
    C⊆J ∧
      (J.card:ℝ)*A+(C.card:ℝ)*fee≤20*(ρ:ℝ)*((ρ:ℝ)+1)*A+
        20*((w:ℝ)+1)*((ρ:ℝ)+1)*fee ∧
      far+(J.card:ℝ)*e≤far+20*(ρ:ℝ)*((ρ:ℝ)+1)*e := by
  intro J C
  classical
  have hJ : (J.card:ℝ)≤20*(ρ:ℝ)*((ρ:ℝ)+1) := by exact_mod_cast exterior_tilt_planar_active_count (b:=b) i ρ
  have hC : (C.card:ℝ)≤20*((w:ℝ)+1)*((ρ:ℝ)+1) := by
    exact_mod_cast exterior_tilt_planar_boundary_labels_card b i ρ w hw
  refine ⟨Finset.filter_subset _ _,add_le_add (mul_le_mul_of_nonneg_right hJ hA)
    (mul_le_mul_of_nonneg_right hC hf),add_le_add_right (mul_le_mul_of_nonneg_right hJ he) far⟩

end TFIMCKG
