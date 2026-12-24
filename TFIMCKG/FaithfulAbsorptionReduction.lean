module
public import TFIMCKG.RegionalAbsorptionDuality
public import TFIMCKG.FaithfulRegionalEvolution

/-! Uniform estimates on faithful joint input states suffice with no
loss of constant, even when the maximizing observable test is pure. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem matrixTraceNorm_real_smul (a : ℝ) (A : Matrix n n ℂ) :
    matrixTraceNorm (a • A)=|a| * matrixTraceNorm A := by
  let F (Y : Matrix n n ℂ) := ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ Y)).toContinuousLinearMap
  have he : F (a • A)=(a:ℂ) • F A := by
    ext X;change (X*(a • A)).trace=(a:ℂ)*((X*A).trace)
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) a A,Matrix.mul_smul,Matrix.trace_smul]
    rfl
  change ‖F (a • A)‖=|a| * ‖F A‖
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]

/-- Approximation by a convex combination with any common faithful
stationary state; no dimension-dependent faithfulness constant is used. -/
theorem traceNorm_on_all_states_of_faithful (Z : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (σ : FaithfulDensityMatrix n) (hZ : Z σ.matrix=0) {ε : ℝ} (hε : 0≤ε)
    (hf : ∀γ : FaithfulDensityMatrix n,matrixTraceNorm (Z γ.matrix)≤ε)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace=1) : matrixTraceNorm (Z ρ)≤ε := by
  by_contra! hx
  let d := matrixTraceNorm (Z ρ)
  have hd : 0<d := hε.trans_lt hx
  let a := (d-ε)/(2*d)
  have ha : 0<a := div_pos (sub_pos.mpr hx) (by positivity)
  have hA : a<1 := by dsimp [a];rw [div_lt_one (by positivity)];linarith
  have hda : a*(2*d)=d-ε := div_mul_cancel₀ _ (by positivity)
  let γ : FaithfulDensityMatrix n := {
    matrix := a • σ.matrix+(1-a) • ρ
    posDef := (σ.posDef.smul ha).add_posSemidef (hρ.smul (sub_nonneg.mpr hA.le))
    trace_one := by rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,σ.trace_one,htr]
                    simp only [←add_smul];simp }
  have hz : Z γ.matrix=(1-a) • Z ρ := by
    change Z (a • σ.matrix+(1-a) • ρ)=_
    simp only [map_add,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,hZ,smul_zero,zero_add]
  have h := hf γ
  rw [hz,matrixTraceNorm_real_smul,abs_of_nonneg (sub_nonneg.mpr hA.le)] at h
  change (1-a)*d≤ε at h
  nlinarith

variable [Nonempty n] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The physical common Gibbs state is annihilated by the nested
return difference, so faithful-input estimates give the same statement
for every positive including singular or entangled input. -/
theorem gaussian_nested_absorption_of_faithful_return {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (q : κ→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (hq : ∀i,(q i).IsHermitian)
    {s t ε : ℝ} (hs : 0≤s) (ht : 0≤t) (hε : 0≤ε)
    (hret : ∀ρ : FaithfulDensityMatrix n,
      let ρt := gaussianStateEvolution hQ q t ρ.matrix
      matrixTraceNorm (gaussianStateEvolution hQ p s ρt-ρt)≤ε) :
    let Φ := gaussianRegionalSemigroupCP hQ p hp s hs
    let Ψ := gaussianRegionalSemigroupCP hQ q hq t ht
    (∀X : Matrix n n ℂ, X.IsHermitian → ‖Ψ (Φ X)-Ψ X‖≤ε*‖X‖) ∧
      ∀X : Matrix n n ℂ, ‖Ψ (Φ X)-Ψ X‖≤2*ε*‖X‖ := by
  apply gaussian_nested_absorption_of_state_return hQ hQ p q hp hq hs ht hε
  intro ρ hρ htr
  let Z := (gaussianStateEvolution hQ p s).comp (gaussianStateEvolution hQ q t) - gaussianStateEvolution hQ q t
  apply traceNorm_on_all_states_of_faithful Z (gibbsDensity Q hQ) _ hε hret hρ htr
  change gaussianStateEvolution hQ p s (gaussianStateEvolution hQ q t (gibbsState Q hQ))-
    gaussianStateEvolution hQ q t (gibbsState Q hQ)=0
  rw [gaussianStateEvolution_gibbs hQ q hq,gaussianStateEvolution_gibbs hQ p hp,sub_self]

end TFIMCKG
