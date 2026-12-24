module
public import TFIMCKG.ExteriorTruncatedWord
public import TFIMCKG.ExteriorMismatchAveraging

/-! The literal weighted time defect estimate for a word of distinct
normalized truncated proposals. This is the exact interface to the
weighted scalar time-shift multiplier. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

theorem exterior_truncatedWord_time_energy {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    {m : ℕ} (p : ι→Matrix n n ℂ) (u : Fin m ↪ ι) (r : FaithfulDensityMatrix n)
    {W c : ℝ} (hW : 0≤W) (hc : 1≤c)
    (hn : ∀ j,‖exteriorTruncatedProposal Q (p (u j)) W‖≤c ∧
      ‖exteriorImaginaryHalf Q (exteriorTruncatedProposal Q (p (u j)) W)‖≤c) :
    let A := (List.ofFn fun j => exteriorTruncatedProposal Q (p (u j)) W).prod
    (∫v,gaussianParentTimeWeight v *
      (cutHSNorm (exteriorContourSignal Q A r v-exteriorContourSignal Q A r ((v:ℂ)-Complex.I/2)))^2) ≤
      c^(2*m)*(m:ℝ)*(|(2*Real.pi*gaussianNormalization)⁻¹| * (Real.sqrt (2*W)*Real.exp ((W+1)^2/4)))^2*
        gaussianParentForm Q p (CFC.sqrt r.matrix) := by
  classical
  intro A
  let Y := CFC.sqrt r.matrix
  let C := c^(2*m)*(m:ℝ)*(|(2*Real.pi*gaussianNormalization)⁻¹| * (Real.sqrt (2*W)*Real.exp ((W+1)^2/4)))^2
  let q (j : ι) (v : ℝ) := gaussianParentTimeWeight v * ∫z,gaussianParentGradientDensity Q (p j) Y v z
  let F (v : ℝ) := gaussianParentTimeWeight v *
    (cutHSNorm (exteriorContourSignal Q A r v-exteriorContourSignal Q A r ((v:ℂ)-Complex.I/2)))^2
  have hC : 0≤C := by dsimp [C]; positivity
  have hF₀ (v : ℝ) : 0≤F v := mul_nonneg (gaussianParentTimeWeight_pos v).le (sq_nonneg _)
  have hp (v : ℝ) : F v≤C*(∑j:Fin m,q (u j) v) := by
    unfold F
    rw [exteriorContourSignal_defect_norm,←exteriorProposalGradientMap_apply]
    calc
      _≤gaussianParentTimeWeight v*(C*(∑j:Fin m,∫z,gaussianParentGradientDensity Q (p (u j)) Y v z)) :=
        mul_le_mul_of_nonneg_left (exteriorTruncatedWord_gradient_bound hQ (fun j=>p (u j)) Y v hW hc hn)
          (gaussianParentTimeWeight_pos v).le
      _=_ := by simp only [q,←Finset.mul_sum];ring
  have hq (j : ι) : Integrable (q j) := integrable_gaussianParentProposalTimeIntegrand hQ (p j) Y
  have hG : Integrable (fun v=>C*(∑j:Fin m,q (u j) v)) :=
    (integrable_finsetSum _ (fun j _=>hq (u j))).const_mul _
  have hFc : Continuous F := by
    have h₁ : Continuous (fun v:ℝ=>exteriorContourSignal Q A r v) := by
      simp_rw [exterior_contour_finite_exponential hQ A r]
      fun_prop
    have h₂ : Continuous (fun v:ℝ=>exteriorContourSignal Q A r ((v:ℂ)-Complex.I/2)) := by
      simp_rw [exterior_contour_finite_exponential hQ A r]
      fun_prop
    have hW' : Continuous gaussianParentTimeWeight := by
      unfold gaussianParentTimeWeight
      have hh : Continuous (fun v : ℝ=>Real.cosh (2*Real.pi*v)) := by fun_prop
      exact hh.inv₀ (fun v=> (Real.cosh_pos _).ne')
    exact hW'.mul ((exterior_cutHSNorm_continuous.comp (h₁.sub h₂)).pow 2)
  have hF : Integrable F := hG.mono' hFc.aestronglyMeasurable (ae_of_all _ fun v=>by
    rw [Real.norm_of_nonneg (hF₀ v)]; exact hp v)
  have h := integral_mono hF hG hp
  have hqI (j : ι) : (∫v,q j v)=gaussianParentProposalForm Q (p j) Y := rfl
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>hq (u j))] at h
  simp_rw [hqI] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC
  change ∑ j : Fin m,gaussianParentProposalForm Q (p (u j)) Y≤
    ∑ j : ι,gaussianParentProposalForm Q (p j) Y
  calc
    _=(∑ j∈(Finset.univ : Finset (Fin m)).map u, gaussianParentProposalForm Q (p j) Y) := by simp
    _≤_ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>gaussianParentProposalForm_nonneg ..)

end TFIMCKG
