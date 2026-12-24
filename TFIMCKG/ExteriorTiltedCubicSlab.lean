module
public import TFIMCKG.ExteriorTiltedPhysicalSourceCopies
public import TFIMCKG.ExteriorTiltedSlabRadii
public import TFIMCKG.ExteriorTiltedPlanarSlabBudget

/-! Literal physical reversed slab and actual deleted matrix in Prop.6.4.
All uniform time variation is the signed cubic TFIM path derivative;
only the removed matrix, never the exterior field, is norm capped. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ} {b : Boundary}

theorem exterior_tilt_cubic_term_variation
    (K g : ℝ) (hK : 0≤K) (hg : 0≤g)
    (j : CutTermLabel L b) (u s h : ℝ) (hu : 0≤u) (hus : u≤s) (hs : s≤1) (hd : s-u≤h) :
    ‖exteriorTiltPhysicalTerm (disorderedManuscriptK K) (disorderedManuscriptG g) j s-
      exteriorTiltPhysicalTerm (disorderedManuscriptK K) (disorderedManuscriptG g) j u‖≤
      (3*max K g)*h := by
  let f := exteriorTiltPhysicalTerm (disorderedManuscriptK K) (disorderedManuscriptG g) j
  let f' v := cutTermMatrix (disorderedManuscriptKd K v) (disorderedManuscriptGd g v) j
  have hM : 0≤3*max K g := by positivity
  have hb (v : ℝ) (hv : v∈Icc u s) : ‖f' v‖≤3*max K g := by
    obtain ⟨hL,hR⟩ := disorderedManuscript_derivatives_bound K g hK hg v
      ⟨hu.trans hv.1,hv.2.trans hs⟩
    exact (cutTerm_norm_le _ _ j).trans (max_le
      (hL.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      (hR.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))))
  have hD (v : ℝ) (_ : v∈Icc u s) : HasDerivWithinAt f (f' v) (Icc u s) v :=
    (exterior_tilt_phys_label_deriv K g j v).hasDerivWithinAt
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hD (fun v hv=>hb v (mem_Icc_of_Ico hv)) s ⟨hus,le_rfl⟩
  exact hh.trans (mul_le_mul_of_nonneg_left hd hM)

theorem exterior_tilt_kept_field_hermitian (K g : ℝ→ℝ) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (F : SpinCutMatrix (Site L)) (hF : F.IsHermitian) (s u : ℝ) :
    (exteriorTiltKeptField K g i ρ w j F s u).IsHermitian := by
  unfold exteriorTiltKeptField
  apply hF.add
  change IsSelfAdjoint _
  apply isSelfAdjoint_sum
  intro k _
  exact (cutTerm_isHermitian (K s) (g s) k).sub (cutTerm_isHermitian (K u) (g u) k)

theorem exterior_tilt_removed_matrix_hermitian (K g : ℝ→ℝ) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (s u : ℝ) :
    (exteriorTiltRemovedMatrix K g i ρ w j s u).IsHermitian := by
  unfold exteriorTiltRemovedMatrix
  change IsSelfAdjoint _
  apply isSelfAdjoint_sum
  intro k _
  exact (cutTerm_isHermitian (K s) (g s) k).sub (cutTerm_isHermitian (K u) (g u) k)

theorem exterior_tilt_unremoved_field_hermitian (K g : ℝ→ℝ)
    (J : Finset (CutTermLabel L b)) (F : SpinCutMatrix (Site L)) (hF : F.IsHermitian) (s u : ℝ) :
    (F+∑k,if k∈J then 0 else exteriorTiltPhysicalTerm K g k s-exteriorTiltPhysicalTerm K g k u).IsHermitian := by
  apply hF.add
  change IsSelfAdjoint _
  apply isSelfAdjoint_sum
  intro k _
  by_cases hk : k∈J
  · simp [hk,IsSelfAdjoint]
  · simp only [hk,ite_false]
    exact (cutTerm_isHermitian (K s) (g s) k).sub (cutTerm_isHermitian (K u) (g u) k)

theorem exterior_tilt_removed_cubic_budget
    (K g : ℝ) (hK : 0≤K) (hg : 0≤g)
    (i : Site L) (ρ w : ℕ) (j : CutTermLabel L b)
    (hJ : j∈exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ))
    (u s h : ℝ) (hh : 0≤h) (hu : 0≤u) (hus : u≤s) (hs : s≤1) (hd : s-u≤h) :
    ‖exteriorTiltRemovedMatrix (disorderedManuscriptK K) (disorderedManuscriptG g) i ρ w j s u‖ ≤
      if j∈exteriorTiltBoundaryLabels b i ρ w then (10*(2*(w+1)+1)^2:ℕ)*((3*max K g)*h) else 0 := by
  exact exterior_tilted_removed_charged_budget _ _ i ρ w j s u _ (by positivity) hJ
    (fun k=>exterior_tilt_cubic_term_variation K g hK hg k u s h hu hus hs hd)

end TFIMCKG
