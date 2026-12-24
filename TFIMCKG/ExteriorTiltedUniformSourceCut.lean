module
public import TFIMCKG.ExteriorTiltedDyadicLPPLBias
import all TFIMCKG.ExteriorTiltedFarUniformCoefficient

/-! The exact normalized-source comparison on the actual collar. Both
operator screening and centering are volume-uniform, with scalar LPPL
used only for the latter and no extra hypothesis for nondyadic radii. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
variable {L : ℕ}

def exteriorTiltMinVelocityFraction (M : ℝ) : ℝ :=
  Real.pi/(Real.pi+1+20*M*Real.exp 1)

theorem exterior_tilt_min_velocity_fraction (M K g : ℝ) (hM : 0≤M) (hKg : max |K| |g|≤M) :
    0<exteriorTiltMinVelocityFraction M ∧ exteriorTiltMinVelocityFraction M≤exteriorFarVelocityFraction K g := by
  unfold exteriorTiltMinVelocityFraction exteriorFarVelocityFraction exteriorFarVelocity
  refine ⟨div_pos Real.pi_pos (by positivity),?_⟩
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hKg (Real.exp_pos 1).le]

set_option maxHeartbeats 1000000 in
theorem exterior_tilted_uniform_normalized_source_cut
    (M : ℝ) (hM : 0≤M) (L : ℕ) (b : Boundary) (K g : ℝ) (hKg : max |K| |g|≤M)
    (x : Site L) (R₀ ℓ : ℕ) (hR₀ : 0<R₀) (hℓ : 2*(R₀+1)≤ℓ)
    (X F : SpinCutMatrix (Site L)) (hF : F.IsHermitian)
    (hX : X∈spinCutAlgebra (spinLightConeBall b x R₀:Set (Site L))) (hXn : ‖X‖≤1)
    (hFcut : F∈spinCutAlgebra ((spinLightConeBall b x ℓ:Set (Site L))ᶜ))
    (B a : ℝ) (hB : 0≤B) (ha : 0<a) :
    let Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    (∀j : ℕ,
      let e := exteriorRegisterReindex (spinRegisterSplit
        (spinLightConeBall b x (exteriorDyadicRadius R₀ j)))
      exteriorTiltTestEnvelope (e Q) (physicalEmbedding_hermitian e.toStarAlgHom hQ)
        (e X) (B*Real.exp (-a*(exteriorDyadicRadius R₀ j:ℝ)))) →
    ‖exteriorNormalizedGibbsSource (hQ.add hF) X-exteriorNormalizedGibbsSource hQ X‖≤
      (2*sechExpMoment Real.pi)^2*(2+10*(2*(R₀:ℝ)+1)^2*M)*
        Real.exp (-(exteriorTiltMinVelocityFraction M/2)*(ℓ:ℝ))+
      (B/2)*Real.exp (-(a/2)*(ℓ:ℝ)) := by
  intro Q hQ hLPPL
  have hrl : R₀≤ℓ := by omega
  have hBias := exterior_tilted_physical_LPPL_undiscretized b x R₀ ℓ hR₀ hrl Q X F hQ hF
    hFcut B a hB ha hLPPL
  let W := spinLightConeBall b x R₀
  let θ := exteriorFarVelocityFraction K g
  let κ := θ*exteriorFarVelocity K g
  have hs := exterior_tilted_normalized_source_collar b K g x R₀ ℓ hrl W (by rfl) X F hX hF
    (B*Real.exp (-(a/2)*(ℓ:ℝ))) hFcut hBias
  obtain ⟨hθ₀,hθmin⟩ := exterior_tilt_min_velocity_fraction M K g hM hKg
  have hθ : 0≤θ := hθ₀.le.trans hθmin
  obtain ⟨hκ₀,hκ⟩ := exterior_tilt_far_κ_bounds K g
  have hSech := exterior_tilt_sech_moment_increase hκ (by linarith [Real.pi_pos])
  have hSech₀ : 0≤sechExpMoment κ :=
    integral_nonneg (fun v=>mul_nonneg (gaussianParentTimeWeight_pos v).le (Real.exp_pos _).le)
  have hCard : (W.card:ℝ)≤(2*(R₀:ℝ)+1)^2 := by
    exact_mod_cast card_spinLightConeBall_le_square b x R₀
  have hcℓ : 2*((R₀:ℝ)+1)≤(ℓ:ℝ) := by exact_mod_cast hℓ
  have hExp : Real.exp (-θ*((ℓ:ℝ)-1-(R₀:ℝ)))≤
      Real.exp (-(exteriorTiltMinVelocityFraction M/2)*(ℓ:ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left
      (show (ℓ:ℝ)/2≤(ℓ:ℝ)-1-(R₀:ℝ) by linarith only [hcℓ]) hθ
    have h2 := mul_le_mul_of_nonneg_right hθmin (show 0≤(ℓ:ℝ)/2 by positivity)
    nlinarith only [h1,h2]
  apply hs.trans
  calc
    _ ≤ (2*sechExpMoment Real.pi)^2*((2+10*(2*(R₀:ℝ)+1)^2*M)*1*
        Real.exp (-(exteriorTiltMinVelocityFraction M/2)*(ℓ:ℝ)))+
        B*Real.exp (-(a/2)*(ℓ:ℝ))/2 := by gcongr
    _ = _ := by ring

end TFIMCKG
