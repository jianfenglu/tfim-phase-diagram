module
public import TFIMCKG.DisorderedManuscriptPath
public import Mathlib.Topology.Order.Compact
/-! The existing scalar thermal clock has a common upper bound for
the exact interpolation. Compactness is used only on this explicit
continuous scalar, never to upgrade pointwise LPPL to uniform LPPL. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Topology

private theorem disordered_integral_exp_abs {a : ℝ} (ha : 0<a) :
    (∫ x : ℝ,Real.exp (-a*|x|))=2/a := by
  have h₁ : (∫ x in Iic (0:ℝ),Real.exp (-a*|x|))=a⁻¹ := by
    calc
      _ = ∫ x in Iic (0:ℝ),Real.exp (a*x) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro x hx
        change Real.exp (-a*|x|)=Real.exp (a*x)
        rw [abs_of_nonpos hx,neg_mul_neg]
      _ = _ := by rw [integral_exp_mul_Iic ha]; simp [div_eq_mul_inv]
  have h₂ : (∫ x in Ioi (0:ℝ),Real.exp (-a*|x|))=a⁻¹ := by
    calc
      _ = ∫ x in Ioi (0:ℝ),Real.exp ((-a)*x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change Real.exp (-a*|x|)=Real.exp ((-a)*x)
        rw [abs_of_pos hx]
      _ = _ := by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]; simp [div_eq_mul_inv]
  have h := integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic (exterior_integrable_exp_abs ha)
  rw [compl_Iic,h₁,h₂] at h
  rw [←h]
  ring

theorem disorderedThermalHeatRate_continuous (K G : ℝ→ℝ) (hK : Continuous K)
    (hG : Continuous G) : Continuous (fun s=>exteriorThermalHeatRate (K s) (G s)) := by
  let rad (s : ℝ) := exteriorProposalRadius (K s) (G s)
  have hrP (s : ℝ) : 0<rad s := exteriorProposalRadius_pos _ _
  have hr : Continuous rad := by
    unfold rad exteriorProposalRadius
    apply Continuous.inv₀ (by fun_prop)
    intro s
    positivity
  have htail (s : ℝ) : exteriorClockTailConstant (K s) (G s)=
      |(2*Real.pi*gaussianNormalization)⁻¹| *
        (Real.exp ((rad s)^2)*(2*exteriorClockProposalScale))*(2/(rad s/2)) := by
    unfold exteriorClockTailConstant
    change |(2*Real.pi*gaussianNormalization)⁻¹| * (Real.exp ((rad s)^2)*(2*exteriorClockProposalScale)) * (∫ z : ℝ, Real.exp (-(rad s/2)*|z|)) = _
    rw [disordered_integral_exp_abs (half_pos (hrP s))]
  have ht : Continuous (fun s=>exteriorClockTailConstant (K s) (G s)) := by
    simp_rw [htail]
    have hden : ∀ s,rad s/2≠0 := fun s=>(half_pos (hrP s)).ne'
    fun_prop
  have hl : Continuous (fun s=>Real.log (max 1 (exteriorClockTailConstant (K s) (G s)))) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have harg : (0:ℝ)<max 1 (exteriorClockTailConstant (K s) (G s)) :=
      zero_lt_one.trans_le (le_max_left _ _)
    exact (Real.continuousAt_log harg.ne').comp (x:=s)
      (((continuous_const : Continuous (fun _ : ℝ=>(1:ℝ))).max ht).continuousAt)
  have hW : Continuous (fun s=>exteriorClockLinearW (K s) (G s)) := by
    unfold exteriorClockLinearW
    have hne : ∀ s,exteriorProposalRadius (K s) (G s)≠0 := fun s=>(hrP s).ne'
    change Continuous (fun s=>(2/rad s)*
      (3+Real.log (max 1 (exteriorClockTailConstant (K s) (G s)))+Real.log 4))
    have hne' : ∀ s,rad s≠0 := hne
    fun_prop
  have hLoc : Continuous (fun s=>exteriorClockLocalExponent (K s) (G s)) := by
    unfold exteriorClockLocalExponent exteriorClockEnergyExponent exteriorClockInverseExponent
    fun_prop
  have hVar : Continuous (fun s=>exteriorVarFinalConstant (K s) (G s)) := by
    unfold exteriorVarFinalConstant exteriorVarLambda exteriorVarEnvelope
    fun_prop
  unfold exteriorThermalHeatRate
  fun_prop

theorem disorderedManuscript_heatCeiling (K g : ℝ) :
    ∃ k : ℝ,0≤k ∧ ∀s∈Icc (0:ℝ) 1,
      exteriorThermalHeatRate (disorderedManuscriptK K s) (disorderedManuscriptG g s)≤k := by
  let F (s : ℝ) := exteriorThermalHeatRate (disorderedManuscriptK K s) (disorderedManuscriptG g s)
  have h : Continuous F := disorderedThermalHeatRate_continuous _ _
    (continuous_iff_continuousAt.mpr fun s=>(disorderedManuscriptK_deriv K s).continuousAt)
    (continuous_iff_continuousAt.mpr fun s=>(disorderedManuscriptG_deriv g s).continuousAt)
  obtain ⟨k,hk⟩ := isCompact_Icc.bddAbove_image (K:=Icc (0:ℝ) 1) h.continuousOn
  exact ⟨max k 0,le_max_right _ _,fun s hs=>(hk (mem_image_of_mem F hs)).trans (le_max_left _ _)⟩

end TFIMCKG
