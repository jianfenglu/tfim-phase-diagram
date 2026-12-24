module
public import TFIMCKG.CriticalDarkHeatSpectralFilter
public import TFIMCKG.CriticalDarkIntegratedLift
public import TFIMCKG.CriticalGaussianJumpCutIntegratedWeight
public import TFIMCKG.CriticalGaussianClockMeasure
import all TFIMCKG.GaussianLocalParent

/-! Polarize the actual CKG site energy with the genuine, unnormalized clock.
The operator identity does not assume equality of two candidate generators. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix ComplexOrder CStarAlgebra

section Operators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} [MeasurableSpace I]

theorem critical_clm_eq_of_real_diagonal
    (A B : H→L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ x, (inner ℂ x (A x)).re=(inner ℂ x (B x)).re) : A=B := by
  have ha := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  have hb := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
  suffices hlin : (A : H→ₗ[ℂ] H)=(B : H→ₗ[ℂ] H) by
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun hlin x
  apply (ext_inner_map _ _).1
  intro x
  have h' : (inner ℂ (A x) x).re=(inner ℂ (B x) x).re := by
    have ha' : inner ℂ (A x) x=inner ℂ x (A x) := ha x x
    have hb' : inner ℂ (B x) x=inner ℂ x (B x) := hb x x
    rw [ha',hb',h x]
  calc
    _ = ((inner ℂ (A x) x).re:ℂ) := (ha.coe_re_inner_apply_self x).symm
    _ = ((inner ℂ (B x) x).re:ℂ) := congrArg Complex.ofReal h'
    _ = _ := hb.coe_re_inner_apply_self x

theorem criticalAuxDarkIntegralParent_selfAdjoint (μ : Measure I) (J : I → (H→L[ℂ] H))
    (hJ : Integrable (fun i=>star (J i)*J i) μ) :
    IsSelfAdjoint (criticalAuxDarkIntegralParent μ J) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).2
  intro x
  let e := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)
  have he := e.integral_comp_comm hJ
  change (∫ i, inner ℂ x ((star (J i)*J i) x) ∂μ)=
    inner ℂ x ((criticalAuxDarkIntegralParent μ J) x) at he
  have hreal : (∫ i, inner ℂ x ((star (J i)*J i) x) ∂μ) =
      Complex.ofReal (∫ i, ‖J i x‖^2 ∂μ) := by
    calc
      _ = (∫ i, (Complex.ofReal (‖J i x‖^2)) ∂μ) := by
        apply integral_congr_ae
        exact ae_of_all _ fun i=>by
          change inner ℂ x ((star (J i)*J i) x) = Complex.ofReal (‖J i x‖^2)
          rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
            inner_self_eq_norm_sq_to_K]
          exact (Complex.ofReal_pow _ _).symm
      _ = _ := integral_ofReal (𝕜:=ℂ) (μ:=μ)
  have hRight : inner ℂ x ((criticalAuxDarkIntegralParent μ J) x) =
      Complex.ofReal (∫ i, ‖J i x‖^2 ∂μ) := he.symm.trans hreal
  have hLeft : inner ℂ ((criticalAuxDarkIntegralParent μ J) x) x =
      Complex.ofReal (∫ i, ‖J i x‖^2 ∂μ) := by
    calc
      _ = star (inner ℂ x ((criticalAuxDarkIntegralParent μ J) x)) :=
        (inner_conj_symm (criticalAuxDarkIntegralParent μ J x) x).symm
      _ = _ := by rw [hRight]; simp
  change star (inner ℂ ((criticalAuxDarkIntegralParent μ J) x) x)=
    inner ℂ ((criticalAuxDarkIntegralParent μ J) x) x
  rw [hLeft]
  exact Complex.conj_ofReal _

theorem criticalAuxDarkIntegralParent_real_form_integrable
    (μ : Measure I) (J : I → (H→L[ℂ] H))
    (hJ : Integrable (fun i=>star (J i)*J i) μ) (x : H) :
    Integrable (fun i=>(inner ℂ x ((star (J i)*J i) x)).re) μ := by
  let e : (H→L[ℂ] H)→L[ℝ]ℝ := Complex.reCLM.comp (((innerSL ℂ x).comp
    (ContinuousLinearMap.apply ℂ H x)).restrictScalars ℝ)
  exact e.integrable_comp hJ

theorem criticalAuxDarkIntegralParent_real_form (μ : Measure I) (J : I → (H→L[ℂ] H))
    (hJ : Integrable (fun i=>star (J i)*J i) μ) (x : H) :
    (inner ℂ x ((criticalAuxDarkIntegralParent μ J) x)).re=
      ∫ i,(inner ℂ x ((star (J i)*J i) x)).re ∂μ := by
  let e := Complex.reCLM.comp (((innerSL ℂ x).comp
    (ContinuousLinearMap.apply ℂ H x)).restrictScalars ℝ)
  exact (e.integral_comp_comm hJ).symm

theorem criticalAuxDarkIntegralParent_pos (μ : Measure I) (J : I → (H→L[ℂ] H))
    (hJ : Integrable (fun i=>star (J i)*J i) μ) :
    (criticalAuxDarkIntegralParent μ J).IsPositive := by
  have hA := criticalAuxDarkIntegralParent_selfAdjoint μ J hJ
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  apply (ContinuousLinearMap.isPositive_iff_complex _).2
  intro x
  refine ⟨hs.coe_re_inner_apply_self x,?_⟩
  have hh : inner ℂ ((criticalAuxDarkIntegralParent μ J) x) x =
      inner ℂ x ((criticalAuxDarkIntegralParent μ J) x) := hs x x
  rw [show RCLike.re (inner ℂ ((criticalAuxDarkIntegralParent μ J) x) x) =
      (inner ℂ x ((criticalAuxDarkIntegralParent μ J) x)).re from congrArg Complex.re hh,
    criticalAuxDarkIntegralParent_real_form μ J hJ]
  apply integral_nonneg
  intro p
  change 0≤(inner ℂ x ((star (J p)*J p) x)).re
  rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜:=ℂ)

end Operators
section Physical
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem criticalGaussianClock_parent_square_integrable
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S : Matrix n n ℂ)
    (B : ℝ) (hB : 0≤B)
    (hJ : ∀ v z, ‖criticalGaussianParentJumpCLM Q S v z‖≤B*(1+Real.exp (z/2+1/4))) :
    Integrable (fun p : ℝ×ℝ=>star (criticalGaussianParentJumpCLM Q S p.1 p.2)*
      criticalGaussianParentJumpCLM Q S p.1 p.2) criticalGaussianClockMeasure := by
  rw [criticalGaussianClock_integrable_iff]
  let F (p : ℝ×ℝ) := criticalGaussianParentJumpCLM Q S p.1 p.2
  let E (z : ℝ) := B^2*(gaussianWeight z*(1+Real.exp (z/2+1/4))^2)
  have hcv : Continuous F := criticalGaussianParentJumpCLM_jointContinuous hQ S
  have hn : Continuous gaussianWeight := by unfold gaussianWeight; fun_prop
  have hb : Integrable E := integrable_gaussianCutFrequency.const_mul _
  have bound := integrable_gaussianParentTimeWeight.mul_prod hb
  rw [←Measure.volume_eq_prod] at bound
  refine bound.mono' ?_ (ae_of_all _ ?_)
  · exact (((continuous_gaussianParentTimeWeight.comp continuous_fst).mul (hn.comp continuous_snd)).smul
      (((ContinuousLinearMap.adjoint (𝕜:=ℂ)).continuous.comp hcv).mul hcv)).aestronglyMeasurable
  · intro p
    change ‖(gaussianParentTimeWeight p.1*gaussianWeight p.2)•(star (F p)*F p)‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (gaussianParentTimeWeight_pos _).le (gaussianWeight_pos _).le)]
    have hp := (norm_mul_le (star (F p)) (F p)).trans (by
      simp only [ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]
      exact mul_le_mul (hJ p.1 p.2) (hJ p.1 p.2) (norm_nonneg _)
        (mul_nonneg hB (by positivity)))
    exact (mul_le_mul_of_nonneg_left hp
      (mul_nonneg (gaussianParentTimeWeight_pos _).le (gaussianWeight_pos _).le)).trans_eq
      (by dsimp [E]; ring)

end Physical

set_option maxHeartbeats 1000000 in
theorem tfimCriticalDarkIntegralParent_eq_siteParent (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) :
    let J := fun p : Fin 3×(ℝ×ℝ)=>tfimCriticalDarkJump L b K g x p.1 p.2.1 p.2.2
    Integrable (fun a=>star (J a)*J a) criticalGaussianPauliClockMeasure ∧
    criticalAuxDarkIntegralParent criticalGaussianPauliClockMeasure J = tfimSiteParent L b K g x := by
  let Q := hamiltonian L b K g
  let J := fun p : Fin 3×(ℝ×ℝ)=>tfimCriticalDarkJump L b K g x p.1 p.2.1 p.2.2
  let F := fun p=>star (J p)*J p
  have hQ := hamiltonian_isHermitian L b K g
  obtain ⟨B,D,ν,hB,_,_,hcut⟩ := tfimCriticalDarkJump_cut_pointwise K g
  have hF : Integrable F criticalGaussianPauliClockMeasure := by
    apply criticalGaussianPauliClock_integrable_of_slices F
    · have hJ : Continuous J := continuous_prod_of_discrete_left.mpr (fun a=>
        criticalGaussianParentJumpCLM_jointContinuous hQ (pauliProposals L (x,a)))
      exact (((ContinuousLinearMap.adjoint (𝕜:=ℂ)).continuous.comp hJ).mul hJ).aestronglyMeasurable
    · intro a
      exact criticalGaussianClock_parent_square_integrable hQ (pauliProposals L (x,a))
        B hB (fun v z=>(hcut L b x 1 (by decide) a v z).1)
  refine ⟨hF,?_⟩
  apply critical_clm_eq_of_real_diagonal _ _
    (criticalAuxDarkIntegralParent_selfAdjoint criticalGaussianPauliClockMeasure J hF)
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    change inner ℂ (-(gaussianVectorGenerator hQ (fun a : Fin 3=>pauliProposals L (x,a)) u)) v=
      inner ℂ u (-(gaussianVectorGenerator hQ (fun a : Fin 3=>pauliProposals L (x,a)) v))
    rw [inner_neg_left,inner_neg_right,gaussianVectorGenerator_isSymmetric _ _
      (fun a=>pauliProposals_isHermitian L (x,a))]
  · intro u
    let f (p) := (inner ℂ u (F p u)).re
    have hf : Integrable f criticalGaussianPauliClockMeasure :=
      criticalAuxDarkIntegralParent_real_form_integrable criticalGaussianPauliClockMeasure J hF u
    rw [criticalAuxDarkIntegralParent_real_form _ _ hF]
    change (∫ p,f p ∂criticalGaussianPauliClockMeasure)=_
    rw [criticalGaussianPauliClock_integral_iterated f hf]
    exact tfimCriticalDarkJump_siteEnergy L b K g x u
end TFIMCKG
