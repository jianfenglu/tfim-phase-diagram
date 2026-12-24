module
public import TFIMCKG.ExteriorRegionalRelaxationWindow
import all TFIMCKG.RegionalAbsorptionDuality

/-! Sharp Hermitian operator-norm duality for the local expectation, and
extension to all later times by the actual unital contractive semigroup. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

theorem exterior_regional_hermitian_trace_pair_real {X R : Matrix n n ℂ}
    (hX : X.IsHermitian) (hR : R.IsHermitian) :
    (((X*R).trace.re:ℝ):ℂ)=(X*R).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (X*R).trace=(X*R).trace
  rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hX.eq,hR.eq,Matrix.trace_mul_comm]

theorem exterior_regional_expectation_operator_norm {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian)
    {t eps : ℝ} (ht : 0≤t) (A : Matrix n n ℂ) (hA : A.IsHermitian) (μ : ℝ)
    (h : ∀ρ : FaithfulDensityMatrix n,
      ‖(A*gaussianStateEvolution hQ p t ρ.matrix).trace-(μ:ℂ)‖≤eps) :
    ‖gaussianRegionalSemigroupCP hQ p hp t ht A-(μ:ℂ) • (1:Matrix n n ℂ)‖≤eps := by
  let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
  let Y := Φ A-(μ:ℂ) • (1:Matrix n n ℂ)
  have hY : Y.IsHermitian := (raHermitian Φ (gaussianRegionalSemigroupCP_unital hQ p hp t ht) hA).sub
    (by exact Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  obtain ⟨ρ,hρ,htr,hn⟩ := exists_pure_state_abs_trace_eq_opNorm Y hY
  let Z : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ A)).comp (gaussianStateEvolution hQ p t)-
      (μ:ℂ) • Matrix.traceLinearMap n ℂ ℂ
  have hZ (S : Matrix n n ℂ) (hS : S.trace=1) :
      Z S=(A*gaussianStateEvolution hQ p t S).trace-(μ:ℂ) := by
    change (A*gaussianStateEvolution hQ p t S).trace-(μ:ℂ)*S.trace=_
    rw [hS,mul_one]
  have hh := exterior_regional_norm_bound_from_faithful Z (gibbsDensity Q hQ)
    (fun τ=>by rw [hZ τ.matrix τ.trace_one];exact h τ) ρ hρ htr
  have he : (Y*ρ).trace=Z ρ := by
    change ((Φ A-(μ:ℂ) • (1:Matrix n n ℂ))*ρ).trace=_
    have e : (Φ A*ρ).trace=(A*gaussianStateEvolution hQ p t ρ).trace :=
      (gaussianStateEvolution_trace_dual hQ p hp t A ρ).symm
    rw [sub_mul,Matrix.trace_sub,Matrix.smul_mul,one_mul,Matrix.trace_smul,e,hZ ρ htr,htr,smul_eq_mul,mul_one]
  change ‖Y‖≤eps
  rwa [←hn,he]

theorem exterior_regional_unital_later {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian)
    {s t : ℝ} (hs : 0≤s) (hst : s≤t)
    (A : Matrix n n ℂ) (μ : ℂ) :
    let G := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
    ‖NormedSpace.exp (t • G) A-μ • (1:Matrix n n ℂ)‖≤
      ‖NormedSpace.exp (s • G) A-μ • (1:Matrix n n ℂ)‖ := by
  intro G
  let P := NormedSpace.exp ((t-s) • G)
  have hP : ‖P‖≤1 := gaussianRegionalSemigroup_norm_le hQ p hp _ (sub_nonneg.mpr hst)
  have h1 : P 1=1 := gaussianRegionalSemigroupCP_unital hQ p hp _ (sub_nonneg.mpr hst)
  have he : P*NormedSpace.exp (s • G)=NormedSpace.exp (t • G) := by
    let V := Matrix n n ℂ→L[ℂ]Matrix n n ℂ
    let +nondep : NormedAlgebra ℚ V := .restrictScalars ℚ ℂ _
    change NormedSpace.exp (((t-s:ℝ):ℂ) • G)*NormedSpace.exp ((s:ℂ) • G)=
      NormedSpace.exp ((t:ℂ) • G)
    have hc : Commute (((t-s:ℝ):ℂ) • G) ((s:ℂ) • G) := by
      apply ContinuousLinearMap.ext
      intro v
      change ((t-s:ℝ):ℂ) • G ((s:ℂ) • G v)=(s:ℂ) • G (((t-s:ℝ):ℂ) • G v)
      rw [map_smul,map_smul,smul_smul,smul_smul,mul_comm]
    have heq : (((t-s:ℝ):ℂ) • G)+((s:ℂ) • G)=(t:ℂ) • G := by
      apply ContinuousLinearMap.ext
      intro v
      change ((t-s:ℝ):ℂ) • G v+(s:ℂ) • G v=(t:ℂ) • G v
      rw [←add_smul,←Complex.ofReal_add,sub_add_cancel]
    have hEx := NormedSpace.exp_add_of_commute (𝔸:=V) hc
    exact hEx.symm.trans (congrArg (fun Z : V=>NormedSpace.exp Z) heq)
  have hh : NormedSpace.exp (t • G) A-μ • (1:Matrix n n ℂ)=
      P (NormedSpace.exp (s • G) A-μ • (1:Matrix n n ℂ)) := by
    rw [map_sub,map_smul,h1,←he]
    rfl
  rw [hh]
  exact (P.le_opNorm _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg _))

end TFIMCKG
