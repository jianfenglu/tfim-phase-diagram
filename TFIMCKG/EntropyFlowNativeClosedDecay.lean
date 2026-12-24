module
public import TFIMCKG.GaussianOrdinaryRate
public import TFIMCKG.ExteriorSingularVariational

/-! Extend the exponential entropy estimate from faithful density inputs
to all positive semidefinite normalized inputs, including rank-deficient
states. The mollifier is mixture with the *same* stationary Gibbs state,
so it commutes exactly with the original Gaussian evolution. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
variable {n a : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype a]

theorem gaussian_closedEntropy_exp_decay_of_faithful_MLSI {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : a→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) (rate : ℝ)
    (hMLSI : ∀ρ : FaithfulDensityMatrix n,rate*umegakiEntropy ρ (gibbsDensity Q hQ)≤
      gaussianEntropyProduction hQ p ρ)
    (A : Matrix n n ℂ) (hA : A.PosSemidef) (htr : A.trace=1) {t : ℝ} (ht : 0≤t) :
    exteriorEntropyClosed (gaussianStateEvolution hQ p t A) (gibbsDensity Q hQ)≤
      Real.exp (-rate*t)*exteriorEntropyClosed A (gibbsDensity Q hQ) := by
  let σ := gibbsDensity Q hQ
  let T := gaussianStateEvolution hQ p t
  have hTA : (T A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (gaussianStateEvolution_positive hQ p hp ht hA.nonneg)
  have hmix (u : ℝ) : T (exteriorAffineMix A σ.matrix u)=exteriorAffineMix (T A) σ.matrix u := by
    unfold exteriorAffineMix
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),
      map_add,map_smul,map_smul]
    have hσ : T σ.matrix=σ.matrix := gaussianStateEvolution_gibbs hQ p hp t
    rw [hσ,←RCLike.real_smul_eq_coe_smul (K:=ℂ),←RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  apply le_of_tendsto_of_tendsto (exterior_entropyClosed_mix_tendsto hTA σ)
    ((exterior_entropyClosed_mix_tendsto hA σ).const_mul (Real.exp (-rate*t)))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu hu₁
  let r := exteriorFaithfulApprox A hA htr σ (show 0<u from hu) hu₁.le
  let γ := gaussianFaithfulEvolution hQ p hp r
  have h := gaussian_umegakiEntropy_exp_decay hQ p hMLSI
    (fun s hs=>gaussianFaithfulEvolution_hasDerivWithinAt hQ p hp r hs) ht
  change umegakiEntropy (γ t) σ≤Real.exp (-rate*t)*umegakiEntropy (γ 0) σ at h
  have h₀ : γ 0=r := gaussianFaithfulEvolution_at_zero hQ p hp r
  rw [h₀] at h
  have hγ : (γ t).matrix=T (exteriorAffineMix A σ.matrix u) := by
    change gaussianStateEvolution hQ p (max 0 t) r.matrix=_
    rw [max_eq_right ht]
    rfl
  rw [←hmix,←hγ,exterior_entropyClosed_faithful]
  have hR : exteriorEntropyClosed (exteriorAffineMix A σ.matrix u) σ=umegakiEntropy r σ :=
    exterior_entropyClosed_faithful r σ
  rw [hR]
  exact h

end TFIMCKG
