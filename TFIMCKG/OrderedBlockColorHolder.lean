module
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! No independence across colors: generalized Hölder turns the
separated within-color Laplace transforms into the desired global
lower-tail estimate with the exact number-of-colors loss. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators ENNReal

variable {Ω I : Type*} [MeasurableSpace Ω]

theorem orderedArmColored_laplace (μ : Measure Ω) (S : Finset I) (hS : S.Nonempty)
    (X : I → Ω → ℝ) (hX : ∀ i∈S, Measurable (X i))
    (u t : ℝ) (n : I → ℝ)
    (hLocal : ∀ i∈S,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-((S.card:ℝ)*t*X i ω))) ∂μ)≤
        ENNReal.ofReal (Real.exp (-(u*n i)))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-(t*∑ i∈S,X i ω))) ∂μ)≤
      ENNReal.ofReal (Real.exp (-(u*(∑ i∈S,n i)/(S.card:ℝ)))) := by
  let D : ℝ := S.card
  let wgt : ℝ := 1/D
  have hD : 0<D := by dsimp [D]; exact_mod_cast hS.card_pos
  have hwgt : 0≤wgt := by unfold wgt; positivity
  have hOne : D*wgt=1 := by unfold wgt; field_simp
  have hSum : (∑ _i∈S, wgt)=1 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact hOne
  let f (i : I) (ω : Ω) := ENNReal.ofReal (Real.exp (-(D*t*X i ω)))
  have hf (i : I) (hi : i∈S) : AEMeasurable (f i) μ := by
    apply Measurable.aemeasurable
    unfold f
    fun_prop (disch := exact hX i hi)
  have hRoot (v : ℝ) : (ENNReal.ofReal (Real.exp v))^wgt =
      ENNReal.ofReal (Real.exp (v*wgt)) := by
    calc
      _ = ENNReal.ofReal ((Real.exp v)^wgt) := (ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hwgt)
      _ = _ := congrArg ENNReal.ofReal (Real.exp_mul _ _).symm
  have hFn (ω : Ω) :
      (∏ i∈S,(f i ω)^wgt)=ENNReal.ofReal (Real.exp (-(t*∑ i∈S,X i ω))) := by
    unfold f
    simp_rw [hRoot]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),← Real.exp_sum]
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    calc
      _ = ∑ i∈S, -(t*X i ω) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          -(D*t*X i ω)*wgt = -(t*X i ω)*(D*wgt) := by ring
          _ = _ := by rw [hOne,mul_one]
      _ = _ := by rw [Finset.sum_neg_distrib,Finset.mul_sum]
  have hRd :
      (∏ i∈S,(ENNReal.ofReal (Real.exp (-(u*n i))))^wgt) =
        ENNReal.ofReal (Real.exp (-(u*(∑ i∈S,n i)/D))) := by
    simp_rw [hRoot]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),← Real.exp_sum]
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    calc
      _ = ∑ i∈S,(-u/D)*n i := by
        apply Finset.sum_congr rfl
        intro i _
        unfold wgt
        ring
      _ = _ := by rw [←Finset.mul_sum]; ring
  calc
    _ = ∫⁻ ω, ∏ i∈S, (f i ω)^wgt ∂μ := by simp_rw [hFn]
    _ ≤ ∏ i∈S, (∫⁻ ω,f i ω ∂μ)^wgt :=
      ENNReal.lintegral_prod_norm_pow_le S hf hSum (fun _ _ => hwgt)
    _ ≤ _ := (Finset.prod_le_prod' (fun i hi => by gcongr; exact hLocal i hi)).trans_eq hRd

theorem orderedArmColored_lower_tail (μ : Measure Ω) (S : Finset I) (hS : S.Nonempty)
    (X : I → Ω → ℝ) (hX : ∀ i∈S, Measurable (X i))
    (u t z : ℝ) (ht : 0≤t) (n : I → ℝ)
    (hLocal : ∀ i∈S,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-((S.card:ℝ)*t*X i ω))) ∂μ)≤
        ENNReal.ofReal (Real.exp (-(u*n i)))) :
    μ {ω | (∑ i∈S,X i ω)≤z} ≤
      ENNReal.ofReal (Real.exp (t*z-u*(∑ i∈S,n i)/(S.card:ℝ))) := by
  let f (ω : Ω) := ENNReal.ofReal (Real.exp (-(t*∑ i∈S,X i ω)))
  let c := ENNReal.ofReal (Real.exp (t*z))
  have hfSum : Measurable (fun ω => ∑ i∈S,X i ω) :=
    Finset.measurable_fun_sum S hX
  have hf : Measurable f := by
    unfold f
    fun_prop
  have hMark := meas_le_lintegral₀ (μ:=μ) (f:=fun ω=>c*f ω) ((measurable_const.mul hf).aemeasurable)
    (s:={ω | (∑ i∈S,X i ω)≤z}) (fun ω h => by
      change 1≤ENNReal.ofReal (Real.exp (t*z))*ENNReal.ofReal (Real.exp (-(t*∑ i∈S,X i ω)))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      have he : 1≤Real.exp (t*z+ -(t*∑ i∈S,X i ω)) := by
        apply Real.one_le_exp_iff.mpr
        change (∑ i∈S,X i ω)≤z at h
        nlinarith only [mul_le_mul_of_nonneg_left h ht]
      simpa using (ENNReal.ofReal_le_ofReal he))
  calc
    _ ≤ ∫⁻ ω,c*f ω ∂μ := hMark
    _ = c*(∫⁻ ω,f ω ∂μ) := lintegral_const_mul c hf
    _ ≤ c*ENNReal.ofReal (Real.exp (-(u*(∑ i∈S,n i)/(S.card:ℝ)))) :=
      mul_le_mul_right (orderedArmColored_laplace μ S hS X hX u t n hLocal) _
    _ = _ := by unfold c; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,sub_eq_add_neg]

end TFIMCKG
