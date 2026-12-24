module
public import TFIMCKG.ExteriorRegionalCutLPPL
public import TFIMCKG.ExteriorRegionalRelaxationDuality

/-! The real scalar LPPL test is lifted back to an exact complex trace
expectation on a Hermitian physical observable. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {L : ℕ}

theorem exterior_regional_cut_LPPL_expectation
    (b : Boundary) (K g : ℝ) (x : Site L) (R₀ R : ℕ) (hR₀ : 0<R₀) (hR : R₀≤R)
    (D : Finset (Site L)) (hPad : spinLightConeBall b x (R+1)⊆D)
    (X : SpinCutMatrix (Site L)) (hX : X.IsHermitian)
    (F c : ℝ) (hF : 0≤F) (hc : 0<c)
    (hLPPL : ∀j : ℕ,
      let S := spinLightConeBall b x (exteriorDyadicRadius R₀ j)
      let E := exteriorRegisterReindex (spinRegisterSplit S)
      let H := hamiltonian L b K g
      exteriorTiltTestEnvelope (E H) (physicalEmbedding_hermitian E.toStarAlgHom (hamiltonian_isHermitian L b K g))
        (E X) (F*Real.exp (-c*(exteriorDyadicRadius R₀ j:ℝ)))) :
    let A := exteriorRegisterReindex (spinRegisterSplit D).symm
    let J := physicalIdleEmbedding (n:=SpinConfig D) (m:=SpinConfig (SpinOutside D))
    let Q := J (regionalCompressedHamiltonian b K g D)
    let hQ := physicalEmbedding_hermitian J (regionalCompressedHamiltonian_hermitian b K g D)
    let σ := gibbsDensity (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
    ∀ V : Matrix (SpinConfig D×SpinConfig (SpinOutside D)) (SpinConfig D×SpinConfig (SpinOutside D)) ℂ,
      ∀ hV : V.IsHermitian, compressedExterior D (spinLightConeBall b x R) V →
      let γ := gibbsDensity (Q+V) (hQ.add hV)
      ‖(A.symm X*γ.matrix).trace-(X*σ.matrix).trace‖≤F*Real.exp (-(c/2)*(R:ℝ)) := by
  intro A J Q hQ σ V hV hExt γ
  obtain ⟨W,hW,hWc,hLift⟩ :=
    exterior_regional_compressed_tilt_actual_exterior b K g x R D hPad V hV hExt
  let H := hamiltonian L b K g
  let hH := hamiltonian_isHermitian L b K g
  let τ := gibbsDensity (H+W) (hH.add hW)
  have h := exterior_tilted_physical_LPPL_undiscretized b x R₀ R hR₀ hR H X W hH hW hWc F c hF hc hLPPL
  have he : (A.symm X*γ.matrix).trace=(X*τ.matrix).trace := by
    rw [←exteriorRegisterReindex_trace (spinRegisterSplit D).symm (A.symm X*γ.matrix),map_mul]
    change (A (A.symm X)*A γ.matrix).trace=_
    rw [StarAlgEquiv.apply_symm_apply,←hLift]
  have hreal : ((((X*τ.matrix).trace-(X*σ.matrix).trace).re:ℝ):ℂ)=
      (X*τ.matrix).trace-(X*σ.matrix).trace := by
    rw [Complex.sub_re,Complex.ofReal_sub,
      exterior_regional_hermitian_trace_pair_real hX τ.posDef.isHermitian,
      exterior_regional_hermitian_trace_pair_real hX σ.posDef.isHermitian]
  rw [he,←hreal,Complex.norm_real,Real.norm_eq_abs]
  change |((X*τ.matrix).trace-(X*σ.matrix).trace).re|≤_
  rw [Matrix.trace_mul_comm X τ.matrix,Matrix.trace_mul_comm X σ.matrix,←Matrix.trace_sub,←sub_mul]
  exact h

end TFIMCKG
