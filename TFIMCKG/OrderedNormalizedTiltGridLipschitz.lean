module
public import TFIMCKG.OrderedPhysicalWorldlineMeshError
public import TFIMCKG.OrderedSignedKernelExteriorContinuity

/-! Quantitative comparison of the exact normalized local kernel when
only the exterior law is approximated on a physical left grid. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal BigOperators Topology Interval

theorem orderedReal_exp_sub_abs_le (C x y : ℝ) (hx : x≤C) (hy : y≤C) :
    |Real.exp x-Real.exp y|≤Real.exp C*|x-y| := by
  have step (a b : ℝ) (h : b≤a) (ha : a≤C) :
      Real.exp a-Real.exp b≤Real.exp C*(a-b) := by
    have hExp : Real.exp a*Real.exp (b-a)=Real.exp b := by
      rw [←Real.exp_add,show a+(b-a)=b by ring]
    have hLin : 1-Real.exp (b-a)≤a-b := by
      linarith [Real.add_one_le_exp (b-a)]
    calc
      _ = Real.exp a*(1-Real.exp (b-a)) := by rw [mul_sub,mul_one,hExp]
      _ ≤ Real.exp a*(a-b) := mul_le_mul_of_nonneg_left hLin (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr h)
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact step x y h hx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using step y x h hy

variable {Ω : Type} [MeasurableSpace Ω]

theorem orderedTiltMean_uniform_energy_error (ν : Measure Ω) [IsProbabilityMeasure ν]
    (E E' F : Ω→ℝ) (hE : Measurable E) (hE' : Measurable E') (hF : Measurable F)
    (B C δ : ℝ) (hB : 0≤B) (hδ : 0≤δ)
    (hBE : ∀ w,|E w|≤C) (hBE' : ∀ w,|E' w|≤C) (hBF : ∀ w,|F w|≤B)
    (hDiff : ∀ w,|E w-E' w|≤δ) :
    |orderedWorldlineTiltMean ν E F-orderedWorldlineTiltMean ν E' F| ≤
      2*B*Real.exp (2*C)*δ := by
  let w := Real.exp ∘ E
  let w' := Real.exp ∘ E'
  have hw : Measurable w := Real.measurable_exp.comp hE
  have hw' : Measurable w' := Real.measurable_exp.comp hE'
  have hw0 (a) : 0≤w a := (Real.exp_pos _).le
  have hw0' (a) : 0≤w' a := (Real.exp_pos _).le
  have hwC (a) : Real.exp (-C)≤w a ∧ w a≤Real.exp C :=
    ⟨Real.exp_le_exp.mpr (abs_le.mp (hBE a)).1,Real.exp_le_exp.mpr (abs_le.mp (hBE a)).2⟩
  have hwC' (a) : Real.exp (-C)≤w' a ∧ w' a≤Real.exp C :=
    ⟨Real.exp_le_exp.mpr (abs_le.mp (hBE' a)).1,Real.exp_le_exp.mpr (abs_le.mp (hBE' a)).2⟩
  have hb {f : Ω→ℝ} (hf : Measurable f) (L : ℝ) (h : ∀ a,|f a|≤L) :
      Integrable f ν := (integrable_const L).mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun a=>by simpa only [Real.norm_eq_abs] using h a))
  have hwi := hb hw (Real.exp C) (fun a=>by rw [abs_of_nonneg (hw0 a)]; exact (hwC a).2)
  have hwi' := hb hw' (Real.exp C) (fun a=>by rw [abs_of_nonneg (hw0' a)]; exact (hwC' a).2)
  have hz : Real.exp (-C)≤∫a,w a ∂ν := by
    simpa using integral_mono (integrable_const (Real.exp (-C))) hwi (fun a=>(hwC a).1)
  have hz' : Real.exp (-C)≤∫a,w' a ∂ν := by
    simpa using integral_mono (integrable_const (Real.exp (-C))) hwi' (fun a=>(hwC' a).1)
  have hp : 0<∫a,w a ∂ν := (Real.exp_pos _).trans_le hz
  have hp' : 0<∫a,w' a ∂ν := (Real.exp_pos _).trans_le hz'
  have hW : Integrable (fun a=>w a*F a) ν := hb (hw.mul hF) (Real.exp C*B) (fun a=>by
    rw [abs_mul,abs_of_nonneg (hw0 a)]
    exact mul_le_mul (hwC a).2 (hBF a) (abs_nonneg _) (Real.exp_pos _).le)
  have hW' : Integrable (fun a=>w' a*F a) ν := hb (hw'.mul hF) (Real.exp C*B) (fun a=>by
    rw [abs_mul,abs_of_nonneg (hw0' a)]
    exact mul_le_mul (hwC' a).2 (hBF a) (abs_nonneg _) (Real.exp_pos _).le)
  let Q' := orderedWorldlineTiltMean ν E' F
  have hQ0 : (∫a,w' a*F a ∂ν)=Q'*(∫a,w' a ∂ν) := by
    change _ = ((∫a,w' a*F a ∂ν)/(∫a,w' a ∂ν))*(∫a,w' a ∂ν)
    rw [div_mul_cancel₀ _ hp'.ne']
  have hQ' : |Q'|≤B := by
    change |(∫a,w' a*F a ∂ν)/(∫a,w' a ∂ν)|≤B
    rw [abs_div,abs_of_pos hp']
    apply (div_le_iff₀ hp').mpr
    calc
      _ ≤ ∫ a,|w' a*F a| ∂ν := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=ν) (fun a=>w' a*F a)
      _ ≤ ∫ a,B*w' a ∂ν := integral_mono hW'.abs (hwi'.const_mul B) (fun a=>by
        rw [abs_mul,abs_of_nonneg (hw0' a),mul_comm B]
        exact mul_le_mul_of_nonneg_left (hBF a) (hw0' a))
      _ = _ := integral_const_mul _ _
  have hWerr (a) : |w a-w' a|≤Real.exp C*δ :=
    (orderedReal_exp_sub_abs_le C (E a) (E' a) (abs_le.mp (hBE a)).2 (abs_le.mp (hBE' a)).2).trans
      (mul_le_mul_of_nonneg_left (hDiff a) (Real.exp_pos _).le)
  have hInt : Integrable (fun a=>(w a-w' a)*(F a-Q')) ν := by
    refine hb ((hw.sub hw').mul (hF.sub measurable_const)) (Real.exp C*δ*(2*B)) (fun a=>?_ )
    rw [abs_mul]
    apply mul_le_mul (hWerr a) _ (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hδ)
    rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hBF a,hQ'])
  have hId :
      (∫a,(w a-w' a)*(F a-Q') ∂ν) =
        (∫a,w a*F a ∂ν)-Q'*(∫a,w a ∂ν) := by
    have he : (fun a=>(w a-w' a)*(F a-Q')) =
        fun a=>(w a*F a-w' a*F a)-(Q'*w a-Q'*w' a) := by funext a; ring
    rw [he]
    calc
      _ = (∫a,w a*F a-w' a*F a ∂ν) - (∫a,Q'*w a-Q'*w' a ∂ν) :=
        integral_sub (hW.sub hW') ((hwi.const_mul Q').sub (hwi'.const_mul Q'))
      _ = ((∫a,w a*F a ∂ν)-(∫a,w' a*F a ∂ν)) -
          ((∫a,Q'*w a ∂ν)-(∫a,Q'*w' a ∂ν)) :=
        congrArg₂ (·-·) (integral_sub hW hW') (integral_sub (hwi.const_mul Q') (hwi'.const_mul Q'))
      _ = _ := by rw [integral_const_mul,integral_const_mul,hQ0]; ring
  have hQuot :
      orderedWorldlineTiltMean ν E F-Q' =
        (∫a,(w a-w' a)*(F a-Q') ∂ν)/(∫a,w a ∂ν) := by
    rw [hId]
    change (∫a,w a*F a ∂ν)/(∫a,w a ∂ν)-Q' = _
    field_simp
  rw [hQuot,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have hn : |∫a,(w a-w' a)*(F a-Q') ∂ν|≤Real.exp C*δ*(2*B) := by
    calc
      _ ≤ ∫a,|(w a-w' a)*(F a-Q')| ∂ν := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ:=ν) (fun a=>(w a-w' a)*(F a-Q'))
      _ ≤ ∫_ : Ω,Real.exp C*δ*(2*B) ∂ν :=
        integral_mono hInt.abs (integrable_const _) (fun a=>by
          rw [abs_mul]
          apply mul_le_mul (hWerr a) _ (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hδ)
          rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hBF a,hQ']))
      _ = _ := by simp
  refine hn.trans ?_
  calc
    _ = (2*B*Real.exp (2*C)*δ)*Real.exp (-C) := by
      have he : Real.exp (2*C)*Real.exp (-C)=Real.exp C := by
        rw [←Real.exp_add,show 2*C + -C = C by ring]
      linear_combination (2*B*δ)*(-he)
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)

end TFIMCKG
