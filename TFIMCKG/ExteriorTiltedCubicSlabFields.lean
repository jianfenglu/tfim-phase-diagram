module
public import TFIMCKG.ExteriorTiltedCubicSlab
public import TFIMCKG.ExteriorTiltedPhysical607Collar
public import TFIMCKG.ExteriorTiltedNearPhysicalClock

/-! Reassemble the material source's exact trimmed Hamiltonian before
applying any analytic estimate. The thresholds are actual open graph
balls, including bond endpoints and their deleted frozen terms. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ} {b : Boundary}

theorem exterior_tilt_slab_exterior_shrink (x : Site L) (r R : ℕ) (h : r≤R)
    (F : SpinCutMatrix (Site L))
    (hF : F∈spinCutAlgebra ((spinLightConeBall b x R:Set (Site L))ᶜ)) :
    F∈spinCutAlgebra ((spinLightConeBall b x r:Set (Site L))ᶜ) := by
  apply exterior_spinCut_mono (compl_subset_compl.mpr ?_) hF
  intro y hy
  exact (mem_spinLightConeBall_iff_dist b x y R).mpr
    (((mem_spinLightConeBall_iff_dist b x y r).mp hy).trans_le h)

theorem exterior_tilted_cubic_slab_far_fields
    (K g : ℝ) (hK : 0≤K) (hg : 0≤g) (i x : Site L) (R ρ ℓ : ℕ)
    (hR : 80≤R) (hρ : R≤2*ρ) (hℓ : 16*(ℓ+1)≤R)
    (j : CutTermLabel L b) (hx : x∈cutTermSupport j)
    (F : SpinCutMatrix (Site L)) (hF : F.IsHermitian)
    (hFc : F∈spinCutAlgebra ((spinLightConeBall b i (ρ+2*(ℓ+1)):Set (Site L))ᶜ))
    (u s h : ℝ) (hh : 0≤h) (hu : 0≤u) (hus : u≤s) (hs : s≤1) (hu_s : s-u≤h)
    (hFar : ρ<2*(tfimCutGraph L b).dist i x)
    (X : SpinCutMatrix (Site L))
    (hX : X∈spinCutAlgebra (cutTermSupport j:Set (Site L)))
    (hJ : j∈exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)) :
    let Kp := disorderedManuscriptK K
    let gp := disorderedManuscriptG g
    let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)
    let E := exteriorTiltRemovedMatrix Kp gp i ρ ℓ j s u
    let F₀ := exteriorTiltKeptField Kp gp i ρ ℓ j F s u
    let H := hamiltonian L b (Kp u) (gp u)
    let c := R/8
    exteriorTiltTrimHamiltonian J (exteriorTiltPhysicalTerm Kp gp) F s u=(H+F₀)+E ∧
      F₀.IsHermitian ∧ E.IsHermitian ∧
      F₀∈spinCutAlgebra ((spinLightConeBall b i c:Set (Site L))ᶜ) ∧
      F₀∈spinCutAlgebra ((spinLightConeBall b x ℓ:Set (Site L))ᶜ) ∧
      E∈spinCutAlgebra ((spinLightConeBall b i c:Set (Site L))ᶜ) ∧
      X∈spinCutAlgebra ((spinLightConeBall b i c:Set (Site L))ᶜ) ∧
      c+ℓ≤(tfimCutGraph L b).dist i x ∧
      ‖E‖≤(if j∈exteriorTiltBoundaryLabels b i ρ ℓ then (10*(2*(ℓ+1)+1)^2:ℕ)*((3*max K g)*h) else 0) := by
  intro Kp gp J E F₀ H c
  obtain ⟨_,_,hcρ,_,_,hf⟩ := exterior_tilted_slab_concrete_radii R ρ ℓ
    ((tfimCutGraph L b).dist i x) hR hρ hℓ
  have hff : c+(ℓ+1)≤(tfimCutGraph L b).dist i x ∧ c+1≤(tfimCutGraph L b).dist i x := by
    simpa only [if_neg (not_le.mpr hFar)] using hf
  obtain ⟨hF₀c,hF₀x⟩ := exterior_tilt_slab_field_both_supports Kp gp i x ρ ℓ (2*(ℓ+1))
    j hx (by omega) hJ F s u hFc
  refine ⟨exterior_tilted_slab_literal_split Kp gp i ρ ℓ j F s u,
    exterior_tilt_kept_field_hermitian Kp gp i ρ ℓ j F hF s u,
    exterior_tilt_removed_matrix_hermitian Kp gp i ρ ℓ j s u,
    exterior_tilt_slab_exterior_shrink i c ρ hcρ F₀ hF₀c,
    exterior_tilt_slab_exterior_shrink x ℓ (ℓ+1) (by omega) F₀ hF₀x,
    exterior_tilt_slab_exterior_shrink i c ρ hcρ E (exterior_tilt_removed_matrix_support Kp gp i ρ ℓ j s u),
    exterior_tilted_far_active_label_support i c j x hx hff.2 X hX,?_,
    exterior_tilt_removed_cubic_budget K g hK hg i ρ ℓ j hJ u s h hh hu hus hs hu_s⟩
  omega

theorem exterior_tilted_cubic_slab_near_field
    (K g : ℝ) (i x : Site L) (R ρ ℓ : ℕ)
    (hR : 80≤R) (hρ : R≤2*ρ) (hℓ : 16*(ℓ+1)≤R)
    (F : SpinCutMatrix (Site L)) (hF : F.IsHermitian)
    (hFc : F∈spinCutAlgebra ((spinLightConeBall b i (ρ+2*(ℓ+1)):Set (Site L))ᶜ))
    (u s : ℝ) (hNear : 2*(tfimCutGraph L b).dist i x≤ρ) :
    let Kp := disorderedManuscriptK K
    let gp := disorderedManuscriptG g
    let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)
    let F₀ := F+∑k,if k∈J then 0 else exteriorTiltPhysicalTerm Kp gp k s-exteriorTiltPhysicalTerm Kp gp k u
    let H := hamiltonian L b (Kp u) (gp u)
    F₀.IsHermitian ∧ F₀∈spinCutAlgebra ((spinLightConeBall b x (R/8):Set (Site L))ᶜ) ∧
      exteriorTiltTrimHamiltonian J (exteriorTiltPhysicalTerm Kp gp) F s u=H+F₀ := by
  intro Kp gp J F₀ H
  obtain ⟨_,_,_,_,_,hN⟩ := exterior_tilted_slab_concrete_radii R ρ ℓ ((tfimCutGraph L b).dist i x) hR hρ hℓ
  have hNX : (tfimCutGraph L b).dist i x+R/8≤ρ := by simpa only [if_pos hNear] using hN
  have hFI := exterior_tilt_slab_exterior_shrink i ρ (ρ+2*(ℓ+1)) (by omega) F hFc
  obtain ⟨hFX,hEq⟩ := exterior_tilt_slab_unremoved_field Kp gp i x ρ (R/8) F s u hNX hFI
  exact ⟨exterior_tilt_unremoved_field_hermitian Kp gp J F hF s u,hFX,hEq⟩

/-- Changing only the representation of a Hermitian Hamiltonian leaves
both exact source and exact normalized Gibbs vector unchanged. -/
theorem exterior_tilt_relabel_slab_residual
    (Q Q' : SpinCutMatrix (Site L)) (hQ : Q.IsHermitian) (hQ' : Q'.IsHermitian)
    (h : Q=Q') (D T : ExteriorLROp (Site L)) (X : SpinCutMatrix (Site L)) :
    let Ω := gaussianVectorizeEquiv _ (gibbsSqrt Q hQ)
    let Ω' := gaussianVectorizeEquiv _ (gibbsSqrt Q' hQ')
    D Ω=D Ω' ∧
      D ((exteriorNormalizedGibbsSource hQ X-T) Ω)=D ((exteriorNormalizedGibbsSource hQ' X-T) Ω') := by
  subst Q'
  exact ⟨rfl,rfl⟩

end TFIMCKG
