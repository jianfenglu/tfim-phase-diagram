module
public import TFIMCKG.EntropyFlowRotationFourier
public import TFIMCKG.ExteriorPhysicalProposalTail
public import TFIMCKG.RealTimeCut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The entropy flow's odd correction as an exact real-time primitive.
Pairing the two orientations before integration removes the zero-frequency
term pointwise, even in degenerate eigenspaces. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Interval
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem entropyFlowRotationWeight_nonneg (t : ℝ) : 0 ≤ entropyFlowRotationWeight t := by
  unfold entropyFlowRotationWeight
  positivity

theorem entropyFlowRotationWeight_continuous : Continuous entropyFlowRotationWeight := by
  unfold entropyFlowRotationWeight
  exact continuous_const.mul (((Real.continuous_cosh.comp (by fun_prop)).pow 2).inv₀
    (fun t => pow_ne_zero _ (Real.cosh_pos (2*Real.pi*t)).ne'))

theorem entropyFlowRotationWeight_bound (t : ℝ) :
    entropyFlowRotationWeight t ≤ 4*Real.pi*Real.exp (-(4*Real.pi)*|t|) := by
  have hc : Real.exp (2*Real.pi*|t|)/2 ≤ Real.cosh (2*Real.pi*t) := by
    rw [← Real.cosh_abs (2*Real.pi*t),abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
      Real.cosh_eq,add_div]
    exact le_add_of_nonneg_right (by positivity)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp (2*Real.pi*|t|)/2) hc 2
  unfold entropyFlowRotationWeight
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) Real.pi_nonneg).trans_eq ?_
  calc
    Real.pi * ((Real.exp (2*Real.pi*|t|)/2)^2)⁻¹ =
        4*Real.pi*(Real.exp (2*Real.pi*|t|)*Real.exp (2*Real.pi*|t|))⁻¹ := by
      field_simp [(Real.exp_pos (2*Real.pi*|t|)).ne']
      ring
    _ = _ := by
      rw [← Real.exp_add,← Real.exp_neg]
      congr 2
      ring

theorem entropyFlowRotationWeight_integrable : Integrable entropyFlowRotationWeight := by
  refine ((exterior_integrable_exp_abs (by positivity : 0 < 4*Real.pi)).const_mul
    (4*Real.pi)).mono' entropyFlowRotationWeight_continuous.aestronglyMeasurable ?_
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (entropyFlowRotationWeight_nonneg t)]
    exact entropyFlowRotationWeight_bound t

theorem entropyFlowRotationWeight_moment_integrable {κ : ℝ} (hκ : κ < 4*Real.pi) :
    Integrable (fun t : ℝ => entropyFlowRotationWeight t * |t| * Real.exp (κ*|t|)) := by
  let a := (4*Real.pi-κ)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hcont : Continuous (fun t : ℝ => entropyFlowRotationWeight t * |t| * Real.exp (κ*|t|)) :=
    (entropyFlowRotationWeight_continuous.mul continuous_abs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  refine ((exterior_integrable_exp_abs ha).const_mul (4*Real.pi/a)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have ht : |t| ≤ Real.exp (a*|t|)/a := by
    apply (le_div_iff₀ ha).2
    nlinarith only [Real.add_one_le_exp (a*|t|)]
  have hw := entropyFlowRotationWeight_nonneg t
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ entropyFlowRotationWeight t* |t| *Real.exp (κ*|t|))]
  calc
    _ ≤ (4*Real.pi*Real.exp (-(4*Real.pi)*|t|))*
        (Real.exp (a*|t|)/a)*Real.exp (κ*|t|) := by
      gcongr
      exact entropyFlowRotationWeight_bound t
    _ = _ := by
      calc
        _ = (4*Real.pi/a)*(Real.exp (-(4*Real.pi)*|t|)*Real.exp (a*|t|)*Real.exp (κ*|t|)) := by ring
        _ = _ := by
          rw [← Real.exp_add,← Real.exp_add]
          congr 2
          dsimp [a]
          ring

def entropyFlowRotationMoment (κ : ℝ) : ℝ :=
  ∫ t : ℝ, entropyFlowRotationWeight t * |t| * Real.exp (κ*|t|)

theorem entropyFlowRotationMoment_nonneg (κ : ℝ) :
    0 ≤ entropyFlowRotationMoment κ :=
  integral_nonneg fun t => mul_nonneg (mul_nonneg (entropyFlowRotationWeight_nonneg t)
    (abs_nonneg t)) (Real.exp_pos _).le

def entropyFlowRotationPhase (ω u : ℝ) : ℂ :=
  Complex.exp (Complex.I*(ω:ℂ)*(u:ℂ))

def entropyFlowRotationPhasePrimitive (ω t : ℝ) : ℂ :=
  ∫ u in (0:ℝ)..t, entropyFlowRotationPhase ω u - entropyFlowRotationPhase (-ω) u

private theorem entropyFlowRotationPhase_continuous (ω : ℝ) :
    Continuous (entropyFlowRotationPhase ω) := by
  unfold entropyFlowRotationPhase
  fun_prop

private theorem entropyFlowRotationPhase_norm (ω u : ℝ) :
    ‖entropyFlowRotationPhase ω u‖ = 1 := by
  simp [entropyFlowRotationPhase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

private theorem entropyFlowRotationPhasePrimitive_continuous (ω : ℝ) :
    Continuous (entropyFlowRotationPhasePrimitive ω) := by
  unfold entropyFlowRotationPhasePrimitive
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_id
  exact ((entropyFlowRotationPhase_continuous ω).sub
    (entropyFlowRotationPhase_continuous (-ω))).comp continuous_snd

private theorem entropyFlowRotationPhasePrimitive_norm (ω t : ℝ) :
    ‖entropyFlowRotationPhasePrimitive ω t‖ ≤ 2*|t| := by
  change ‖∫ u in (0:ℝ)..t, _‖ ≤ _
  simpa [mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t)
      (C:=2) (fun u _ => (norm_sub_le _ _).trans_eq (by
        rw [entropyFlowRotationPhase_norm, entropyFlowRotationPhase_norm]
        norm_num)))

private theorem entropyFlowRotationPhase_integrable (ω : ℝ) :
    Integrable (fun t => (entropyFlowRotationWeight t:ℂ)*entropyFlowRotationPhase ω t) := by
  change Integrable (fun t => entropyFlowRotationWeight t • entropyFlowRotationPhase ω t)
  apply entropyFlowRotationWeight_integrable.smul_bdd 1
    (entropyFlowRotationPhase_continuous ω).aestronglyMeasurable
  exact ae_of_all _ fun t => (entropyFlowRotationPhase_norm ω t).le

theorem entropyFlowRotationPhasePrimitive_integrable (ω : ℝ) :
    Integrable (fun t => (entropyFlowRotationWeight t:ℂ)*
      entropyFlowRotationPhasePrimitive ω t) := by
  refine ((entropyFlowRotationWeight_moment_integrable (κ:=0) (by positivity)).const_mul 2).mono'
    ((Complex.continuous_ofReal.comp entropyFlowRotationWeight_continuous).mul
      (entropyFlowRotationPhasePrimitive_continuous ω)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (entropyFlowRotationWeight_nonneg t)]
  simpa [mul_left_comm, mul_comm, mul_assoc] using
    (mul_le_mul_of_nonneg_left (entropyFlowRotationPhasePrimitive_norm ω t)
      (entropyFlowRotationWeight_nonneg t))

private theorem entropyFlowRotationPhase_FTC (ω t : ℝ) :
    (∫ u in (0:ℝ)..t, (Complex.I*(ω:ℂ))*entropyFlowRotationPhase ω u) =
      entropyFlowRotationPhase ω t - 1 := by
  have hd (u : ℝ) : HasDerivAt (entropyFlowRotationPhase ω)
      ((Complex.I*(ω:ℂ))*entropyFlowRotationPhase ω u) u := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x:=u)).const_mul
      (Complex.I*(ω:ℂ))).cexp
    have heq (v : ℝ) : (v:ℂ)*(Complex.I*(ω:ℂ))=Complex.I*(ω:ℂ)*(v:ℂ) := mul_comm _ _
    change HasDerivAt (fun v : ℝ => Complex.exp (Complex.I*(ω:ℂ)*(v:ℂ)))
      ((Complex.I*(ω:ℂ))*Complex.exp (Complex.I*(ω:ℂ)*(u:ℂ))) u
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul,mul_one,heq,
      mul_comm (Complex.exp _) (Complex.I*(ω:ℂ))] using h
  simpa [entropyFlowRotationPhase] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((entropyFlowRotationPhase_continuous ω).const_mul _ |>.intervalIntegrable _ _)
      (a:=(0:ℝ)) (b:=t))

private theorem entropyFlowRotationPhasePrimitive_frequency (ω t : ℝ) :
    (Complex.I*(ω:ℂ))*entropyFlowRotationPhasePrimitive ω t =
      entropyFlowRotationPhase ω t + entropyFlowRotationPhase (-ω) t - 2 := by
  unfold entropyFlowRotationPhasePrimitive
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub
    (((entropyFlowRotationPhase_continuous ω).const_mul _).intervalIntegrable _ _)
    (((entropyFlowRotationPhase_continuous (-ω)).const_mul _).intervalIntegrable _ _),
    entropyFlowRotationPhase_FTC]
  have h (u : ℝ) : (Complex.I*(ω:ℂ))*entropyFlowRotationPhase (-ω) u =
      -((Complex.I*((-ω:ℝ):ℂ))*entropyFlowRotationPhase (-ω) u) := by push_cast; ring
  simp_rw [h]
  rw [intervalIntegral.integral_neg,entropyFlowRotationPhase_FTC]
  ring

private theorem entropyFlowRotationWeight_mass : (∫ t : ℝ, (entropyFlowRotationWeight t:ℂ)) = 1 := by
  simpa [entropyFlowRotationWeightTransform] using entropyFlowRotationWeightTransform_exact 0

private theorem entropyFlowRotationWeightTransform_even (ω : ℝ) :
    entropyFlowRotationWeightTransform (-ω)=entropyFlowRotationWeightTransform ω := by
  rw [entropyFlowRotationWeightTransform_exact,entropyFlowRotationWeightTransform_exact]
  by_cases h : ω=0
  · simp [h]
  · simp only [neg_eq_zero,ite_eq_right h,neg_div,Real.sinh_neg,mul_neg,div_neg,neg_neg]

theorem entropyFlowRotationFilter_eq_primitive (ω : ℝ) :
    (entropyFlowRotationFilter ω:ℂ)=
      (Complex.I/2)*(∫ t : ℝ, (entropyFlowRotationWeight t:ℂ)*
        entropyFlowRotationPhasePrimitive ω t) := by
  by_cases hω : ω=0
  · subst ω
    simp [entropyFlowRotationFilter,entropyFlowRotationPhasePrimitive]
  have hωC : (ω:ℂ)≠0 := by exact_mod_cast hω
  let J := ∫ t : ℝ, (entropyFlowRotationWeight t:ℂ)*
      entropyFlowRotationPhasePrimitive ω t
  have hJ : (Complex.I*(ω:ℂ))*J =
      entropyFlowRotationWeightTransform ω + entropyFlowRotationWeightTransform (-ω) - 2 := by
    unfold J
    rw [← integral_const_mul]
    have hp (t : ℝ) : (Complex.I*(ω:ℂ))*
        ((entropyFlowRotationWeight t:ℂ)*entropyFlowRotationPhasePrimitive ω t) =
        ((entropyFlowRotationWeight t:ℂ)*entropyFlowRotationPhase ω t +
         (entropyFlowRotationWeight t:ℂ)*entropyFlowRotationPhase (-ω) t) -
         (entropyFlowRotationWeight t:ℂ)*2 := by
      rw [mul_left_comm,entropyFlowRotationPhasePrimitive_frequency]
      ring
    simp_rw [hp]
    have hab : Integrable (fun t : ℝ =>
        (entropyFlowRotationWeight t:ℂ)*entropyFlowRotationPhase ω t +
        (entropyFlowRotationWeight t:ℂ)*entropyFlowRotationPhase (-ω) t) :=
      (entropyFlowRotationPhase_integrable ω).add (entropyFlowRotationPhase_integrable (-ω))
    have hc : Integrable (fun t : ℝ => (entropyFlowRotationWeight t:ℂ)*2) :=
      entropyFlowRotationWeight_integrable.ofReal.mul_const (2:ℂ)
    calc
      _ = (∫ t : ℝ, (entropyFlowRotationWeight t:ℂ)*entropyFlowRotationPhase ω t +
          (entropyFlowRotationWeight t:ℂ)*entropyFlowRotationPhase (-ω) t) -
          (∫ t : ℝ, (entropyFlowRotationWeight t:ℂ)*2) := integral_sub hab hc
      _ = _ := by
        rw [integral_add (entropyFlowRotationPhase_integrable ω) (entropyFlowRotationPhase_integrable (-ω)),
          integral_mul_const,entropyFlowRotationWeight_mass,one_mul]
        rfl
  rw [entropyFlowRotationWeightTransform_even,entropyFlowRotationWeightTransform_exact,
    ite_eq_right hω] at hJ
  change _ = (Complex.I/2)*J
  have hsR : Real.sinh (ω/4)≠0 := by
    intro h
    apply hω
    linarith [Real.sinh_injective (h.trans Real.sinh_zero.symm)]
  have hs : (Real.sinh (ω/4):ℂ) ≠ 0 := by exact_mod_cast hsR
  rw [entropyFlowRotationFilter,ite_eq_right hω]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat] at hJ ⊢
  apply mul_left_cancel₀ hωC
  calc
    _ = (ω:ℂ)/(4*(Real.sinh (ω/4):ℂ))-1 := by
      field_simp [hωC,hs]
    _ = _ := by linear_combination -(1/2:ℂ)*hJ

end TFIMCKG
