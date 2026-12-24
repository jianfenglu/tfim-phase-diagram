module
public import TFIMCKG.ExteriorRegionalCutLPPLExpectation
public import TFIMCKG.ExteriorRegionalSelectedCutPhysical

/-! The LPPL observer can sit anywhere in the protected half-ball.
The relevant exterior is then the complement of its own half-radius
ball, exactly as in Proposition 5.7. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {L : ℕ}

theorem exterior_regional_half_ball_inside {b : Boundary} {x y : Site L} (R : ℕ)
    (hy : y∈spinLightConeBall b x (R/2)) :
    spinLightConeBall b y (R/2)⊆spinLightConeBall b x R := by
  intro z hz
  have hxy := (mem_spinLightConeBall_iff_dist b x y (R/2)).mp hy
  have hyz := (mem_spinLightConeBall_iff_dist b y z (R/2)).mp hz
  have h := (tfimCutGraph_reachable b x y).dist_triangle_left z
  exact (mem_spinLightConeBall_iff_dist b x z R).mpr (by omega)

theorem exterior_regional_buffer_half_ball_inside {b : Boundary} {x y : Site L} (R : ℕ)
    (hy : y∈spinLightConeBall b x (R/2)) :
    spinLightConeBall b y (R/2+1)⊆spinLightConeBall b x (R+1) := by
  intro z hz
  have hxy := (mem_spinLightConeBall_iff_dist b x y (R/2)).mp hy
  have hyz := (mem_spinLightConeBall_iff_dist b y z (R/2+1)).mp hz
  have h := (tfimCutGraph_reachable b x y).dist_triangle_left z
  exact (mem_spinLightConeBall_iff_dist b x z (R+1)).mpr (by omega)

theorem exterior_regional_compressed_exterior_mono {D B W : Finset (Site L)}
    (hWB : W⊆B) {a : Type*} [Fintype a] [DecidableEq a]
    (V : Matrix (SpinConfig D×a) (SpinConfig D×a) ℂ)
    (hV : compressedExterior D B V) : compressedExterior D W V :=
  fun X hX=>hV X (exterior_spinCut_mono hWB hX)

theorem exterior_regional_cut_half_observer_bias
    (b : Boundary) (K g : ℝ) (x y : Site L) (R₀ R : ℕ) (hR₀ : 0<R₀) (hR : 2*R₀≤R)
    (hy : y∈spinLightConeBall b x (R/2))
    (D : Finset (Site L)) (hPad : spinLightConeBall b x (R+1)⊆D)
    (X : SpinCutMatrix (Site L)) (hX : X.IsHermitian)
    (F c : ℝ) (hF : 0≤F) (hc : 0<c)
    (hLPPL : ∀j : ℕ,
      let S := spinLightConeBall b y (exteriorDyadicRadius R₀ j)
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
      ‖(A.symm X*γ.matrix).trace-(X*σ.matrix).trace‖≤F*Real.exp (-(c/6)*(R:ℝ)) := by
  intro A J Q hQ σ V hV hExt γ
  have hW := exterior_regional_compressed_exterior_mono (exterior_regional_half_ball_inside R hy) V hExt
  have hBuffer := (exterior_regional_buffer_half_ball_inside R hy).trans hPad
  have hh := exterior_regional_cut_LPPL_expectation b K g y R₀ (R/2) hR₀ (by omega)
    D hBuffer X hX F c hF hc hLPPL V hV hW
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hF
  apply Real.exp_le_exp.mpr
  have h : (R:ℝ)≤3*((R/2:ℕ):ℝ) := by exact_mod_cast (by omega : R≤3*(R/2))
  nlinarith only [mul_le_mul_of_nonneg_left h hc.le]

end TFIMCKG
