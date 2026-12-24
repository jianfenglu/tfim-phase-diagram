module
public import TFIMCKG.ExteriorWindowMatrixIntegral
public import TFIMCKG.ExteriorCommutatorTwirl

/-! Exact two-ended gradient of the normalized, frequency-truncated
proposal. This is a true left/right relation in the manuscript's
normalization, not a truncation of the output state. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

def exteriorTruncatedProposal (Q S : Matrix n n ℂ) (W : ℝ) : Matrix n n ℂ :=
  (2*Real.pi*gaussianNormalization)⁻¹ • exteriorSpectralWindowIntegral (gaussianJump Q S) W

def exteriorProposalGradientMap (Q Y : Matrix n n ℂ) (v : ℝ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  let U := NormedSpace.exp ((Complex.I*(v:ℂ)) • Q)
  let V := NormedSpace.exp ((-Complex.I*(v:ℂ)) • Q)
  let H := NormedSpace.exp ((1/2:ℂ) • Q)
  let K := NormedSpace.exp ((-1/2:ℂ) • Q)
  (LinearMap.mulLeftRight ℝ (U,V*Y)-LinearMap.mulLeftRight ℝ (Y*U*H,K*V)).toContinuousLinearMap

theorem exteriorProposalGradientMap_apply (Q Y A : Matrix n n ℂ) (v : ℝ) :
    exteriorProposalGradientMap Q Y v A=
      heisenbergTime Q A v*Y-Y*heisenbergTime Q
        (NormedSpace.exp ((1/2:ℂ) • Q)*A*NormedSpace.exp ((-1/2:ℂ) • Q)) v := by
  unfold exteriorProposalGradientMap heisenbergTime
  change _*A*(_*Y) - (Y*_*_)*A*(_*_) = _
  noncomm_ring

theorem exteriorTruncated_gradient_exact {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S Y : Matrix n n ℂ) (v W : ℝ) :
    exteriorProposalGradientMap Q Y v (exteriorTruncatedProposal Q S W)=
      (2*Real.pi*gaussianNormalization)⁻¹ • (exteriorFrobWindowIntegral (fun z=>gaussianParentGradient Q S v z Y) W) := by
  let F := exteriorProposalGradientMap Q Y v
  let J := gaussianJump Q S
  have hJ : Continuous J := continuous_gaussianJump_frequency hQ S
  have hj : IntegrableOn J (Icc (-W) W) := hJ.continuousOn.integrableOn_compact isCompact_Icc
  have hF : ∀ z,F (J z)=gaussianParentGradient Q S v z Y := by
    intro z
    exact exteriorProposalGradientMap_apply Q Y (J z) v
  have hg : Continuous (fun z=>gaussianParentGradient Q S v z Y) := by
    simp_rw [←hF]
    exact F.continuous.comp hJ
  have hS : exteriorSpectralWindowIntegrable (fun z=>gaussianParentGradient Q S v z Y) W :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  let U₀ := NormedSpace.exp ((Complex.I*(v:ℂ)) • Q)
  let V₀ := NormedSpace.exp ((-Complex.I*(v:ℂ)) • Q)
  let H₀ := NormedSpace.exp ((1/2:ℂ) • Q)
  let K₀ := NormedSpace.exp ((-1/2:ℂ) • Q)
  have hFrob : exteriorFrobWindowIntegrable (fun z=>gaussianParentGradient Q S v z Y) W := by
    letI G : NormedAddCommGroup (Matrix n n ℂ) := Matrix.frobeniusNormedAddCommGroup
    letI : MetricSpace (Matrix n n ℂ) := G.toMetricSpace
    letI : SeminormedAddCommGroup (Matrix n n ℂ) := G.toSeminormedAddCommGroup
    letI : TopologicalSpace (Matrix n n ℂ) := G.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : NormedSpace ℂ (Matrix n n ℂ) := Matrix.frobeniusNormedSpace
    letI : NormedSpace ℝ (Matrix n n ℂ) := Matrix.frobeniusNormedSpace
    have hJF : Continuous (gaussianJump Q S) := by
      have he : gaussianJump Q S = fun z => ∑ i,∑ j,
          ((gaussianNormalization:ℂ)*(Real.sqrt Real.pi:ℂ)*
            (Real.exp (-((hQ.eigenvalues i-hQ.eigenvalues j-z)^2)/4):ℂ)) • bohrEntry hQ S i j := by
        funext z
        rw [gaussianJump_eq_bohrMultiplier hQ,bohrMultiplier_eq_sum]
      rw [he]
      apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      have hc : Continuous (fun z : ℝ => (gaussianNormalization:ℂ)*(Real.sqrt Real.pi:ℂ)*
            (Real.exp (-((hQ.eigenvalues i-hQ.eigenvalues j-z)^2)/4):ℂ)) := by fun_prop
      exact hc.smul continuous_const
    have hC : Continuous (fun z=>gaussianParentGradient Q S v z Y) := by
      let T := (LinearMap.mulLeftRight ℝ (U₀,V₀*Y)-LinearMap.mulLeftRight ℝ (Y*U₀*H₀,K₀*V₀)).toContinuousLinearMap
      have he : (fun z => gaussianParentGradient Q S v z Y) = fun z => T (J z) := by
        funext z
        change U₀*J z*V₀*Y-Y*(U₀*(H₀*J z*K₀)*V₀)=U₀*J z*(V₀*Y)-(Y*U₀*H₀)*J z*(K₀*V₀)
        noncomm_ring
      rw [he]
      exact T.continuous.comp hJF
    exact hC.continuousOn.integrableOn_compact isCompact_Icc
  rw [exteriorTruncatedProposal,exteriorWindowIntegral_compatible _ W hFrob hS]
  change F (_ • exteriorSpectralWindowIntegral J W)=_
  rw [map_smul,exteriorSpectralWindowIntegral,exteriorSpectralWindowIntegral,←F.integral_comp_comm hj]
  simp only [hF]

theorem exteriorTruncated_gradient_bound {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S Y : Matrix n n ℂ) (v : ℝ) {W : ℝ} (hW : 0≤W) :
    cutHSNorm (exteriorProposalGradientMap Q Y v (exteriorTruncatedProposal Q S W))≤
      |(2*Real.pi*gaussianNormalization)⁻¹| * (Real.sqrt (2*W) * Real.exp ((W+1)^2/4)) *
        Real.sqrt (∫ z,gaussianParentGradientDensity Q S Y v z) := by
  rw [exteriorTruncated_gradient_exact hQ, cutHS_real_smul]
  have h := exterior_gaussian_integrated_gradient hQ S Y v hW
  change cutHSNorm (exteriorFrobWindowIntegral (fun z=>gaussianParentGradient Q S v z Y) W)≤_ at h
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

end TFIMCKG
