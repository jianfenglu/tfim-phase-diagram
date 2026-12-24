module
public import TFIMCKG.CriticalDarkParentLift
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The only numerical shell bound for a signed dissipative difference
comes from the actual two-ended jumps. It is bilinear in the change and
the two uncut amplitudes; no bound on the full generator is incurred. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped CStarAlgebra Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} [MeasurableSpace I]

theorem criticalAuxDarkJump_difference_norm_le
    (J K : H→L[ℂ]H) :
    ‖criticalAuxDarkJump J-criticalAuxDarkJump K‖≤
      4*(‖J‖+‖K‖)*‖J-K‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  change ‖criticalAuxDarkJump J A-criticalAuxDarkJump K A‖≤_
  have hConj :
      star J*A*J-star K*A*K=star J*A*(J-K)+(star (J-K))*A*K := by
    simp only [star_sub,mul_sub,sub_mul]
    abel
  have hGram :
      star J*J-star K*K = star J*(J-K)+star (J-K)*K := by
    simp only [star_sub,mul_sub,sub_mul]
    abel
  have hc₁ : ‖star J*A*(J-K)‖≤‖J‖*‖A‖*‖J-K‖ := by
    calc
      _ ≤ ‖star J*A‖*‖J-K‖ := norm_mul_le _ _
      _ ≤ (‖star J‖*‖A‖)*‖J-K‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = _ := by rw [norm_star]
  have hc₂ : ‖star (J-K)*A*K‖≤‖J-K‖*‖A‖*‖K‖ := by
    calc
      _ ≤ ‖star (J-K)*A‖*‖K‖ := norm_mul_le _ _
      _ ≤ (‖star (J-K)‖*‖A‖)*‖K‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = _ := by rw [norm_star]
  have hc : ‖star J*A*J-star K*A*K‖≤(‖J‖+‖K‖)*‖J-K‖*‖A‖ := by
    rw [hConj]
    apply (norm_add_le _ _).trans
    apply (add_le_add hc₁ hc₂).trans_eq
    ring
  have hg : ‖star J*J-star K*K‖≤(‖J‖+‖K‖)*‖J-K‖ := by
    rw [hGram]
    apply (norm_add_le _ _).trans
    have h1 := norm_mul_le (star J) (J-K)
    have h2 := norm_mul_le (star (J-K)) K
    rw [norm_star] at h1 h2
    exact (add_le_add h1 h2).trans_eq (by ring)
  rw [criticalAuxDarkJump_apply,criticalAuxDarkJump_apply]
  have he :
      (2:ℂ)•(star J*A*J)-(star J*J)*A-A*(star J*J)-
        ((2:ℂ)•(star K*A*K)-(star K*K)*A-A*(star K*K))=
      (2:ℂ)•(star J*A*J-star K*A*K)-(star J*J-star K*K)*A-A*(star J*J-star K*K) := by
    simp only [smul_sub,sub_mul,mul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖(2:ℂ)•(star J*A*J-star K*A*K)-(star J*J-star K*K)*A‖+
        ‖A*(star J*J-star K*K)‖ := norm_sub_le _ _
    _ ≤ (‖(2:ℂ)•(star J*A*J-star K*A*K)‖+‖(star J*J-star K*K)*A‖)+
        ‖A*(star J*J-star K*K)‖ := add_le_add (norm_sub_le _ _) (le_refl _)
    _ ≤ (2*((‖J‖+‖K‖)*‖J-K‖*‖A‖)+(‖J‖+‖K‖)*‖J-K‖*‖A‖)+
        ‖A‖*((‖J‖+‖K‖)*‖J-K‖) := by
      rw [norm_smul,show ‖(2:ℂ)‖=2 by norm_num]
      exact add_le_add (add_le_add (by gcongr)
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))
    _ = _ := by ring

/-- Can be applied first with a two-sided cutoff and then between
successive radii. Integrating the amplitude-error product avoids
factoring a nonintegrable coarse exponential time-light-cone bound. -/
theorem criticalAuxDarkJump_integrated_difference_le
    (μ : Measure I) (J K : I→(H→L[ℂ]H)) (p : I→ℝ)
    (hJ : Integrable (fun i=>criticalAuxDarkJump (J i)) μ)
    (hK : Integrable (fun i=>criticalAuxDarkJump (K i)) μ) (hp : Integrable p μ)
    (hCut : ∀ᵐ i ∂μ,4*(‖J i‖+‖K i‖)*‖J i-K i‖≤p i) :
    ‖(∫ i,criticalAuxDarkJump (J i) ∂μ)-
      (∫ i,criticalAuxDarkJump (K i) ∂μ)‖≤∫ i,p i ∂μ := by
  rw [←integral_sub hJ hK]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (hJ.sub hK).norm hp
  exact hCut.mono fun i hi=>(criticalAuxDarkJump_difference_norm_le (J i) (K i)).trans hi

end TFIMCKG
