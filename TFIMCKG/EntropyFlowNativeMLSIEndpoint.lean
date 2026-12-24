module
public import TFIMCKG.EntropyTransport
public import TFIMCKG.ExteriorRegionalGaussianProduction
public import TFIMCKG.EntropyDissipation

/-! Native final entropy-production bridge. It imports the checked finite-
dimensional Gaussian strip estimate, not an axiom for Gao--Wang. Only the
static square-root inequality from §7 remains an input to this bridge. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem entropyFlow_native_MLSI_from_parent
    {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ)
    (hp : ∀i,(p i).IsHermitian) (C : ℝ) (hC : 0<C)
    (hSR : ∀ Y : Matrix n n ℂ,Y.IsHermitian → ‖gaussianVectorizeEquiv n Y‖=1 →
      squaredTransportEntropy Y (gibbsSqrt Q hQ)≤C*gaussianParentForm Q p Y)
    (ρ : FaithfulDensityMatrix n) :
    C⁻¹*umegakiEntropy ρ (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ p ρ := by
  let Y := CFC.sqrt ρ.matrix
  have hY : Y.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian
  have hY₂ : Y*Y=ρ.matrix := CFC.sqrt_mul_sqrt_self _ ρ.posDef.posSemidef.nonneg
  have hYN : ‖gaussianVectorizeEquiv n Y‖=1 := by
    have hh : ‖gaussianVectorizeEquiv n Y‖^2=1 := by
      rw [gaussianVectorize_norm_sq,←Complex.ofReal_re (gaussianHSNormSq _),←trace_conjTranspose_mul_eq_gaussianHSNormSq,hY.eq,hY₂,ρ.trace_one,
        Complex.one_re]
    nlinarith only [hh,norm_nonneg (gaussianVectorizeEquiv n Y)]
  have hE : squaredTransportEntropy Y (gibbsSqrt Q hQ)=umegakiEntropy ρ (gibbsDensity Q hQ) :=
    squaredTransportEntropy_eq_umegakiEntropy ρ (gibbsDensity Q hQ) hY₂ (gibbsSqrt_mul_self Q hQ)
  have h := hSR Y hY hYN
  rw [hE] at h
  have hpre := (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC.le))
  rw [←mul_assoc,inv_mul_cancel₀ hC.ne',one_mul] at hpre
  exact hpre.trans (exterior_regional_gaussian_production_ge_parent hQ p hp ρ)

theorem entropyFlow_native_faithful_decay_from_parent
    {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ)
    (hp : ∀i,(p i).IsHermitian) (C : ℝ) (hC : 0<C)
    (hSR : ∀ Y : Matrix n n ℂ,Y.IsHermitian → ‖gaussianVectorizeEquiv n Y‖=1 →
      squaredTransportEntropy Y (gibbsSqrt Q hQ)≤C*gaussianParentForm Q p Y)
    (ρ : ℝ→FaithfulDensityMatrix n)
    (hρ : ∀ t∈Ici (0:ℝ),HasDerivWithinAt (fun s=>(ρ s).matrix)
      (gaussianGenerator hQ p (ρ t).matrix) (Ici 0) t)
    {t : ℝ} (ht : 0≤t) :
    umegakiEntropy (ρ t) (gibbsDensity Q hQ)≤
      Real.exp (-C⁻¹*t)*umegakiEntropy (ρ 0) (gibbsDensity Q hQ) :=
  gaussian_umegakiEntropy_exp_decay hQ p (entropyFlow_native_MLSI_from_parent hQ p hp C hC hSR) hρ ht

end TFIMCKG
