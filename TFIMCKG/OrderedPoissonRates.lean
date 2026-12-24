module

public import TFIMCKG.OrderedMarkedMesh
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Exact occupied-cell Poisson rates and their comparison with the
physical TFIM Trotter rates on the same bounded time interval. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology ENNReal NNReal BigOperators

/-- Probability that a Poisson cell of mean r contains a mark. -/
def poissonOccupied (r : ℝ) : ℝ := 1 - Real.exp (-r)

theorem poissonOccupied_mem_Icc {r : ℝ} (hr : 0 ≤ r) :
    poissonOccupied r ∈ Set.Icc (0 : ℝ) 1 := by
  unfold poissonOccupied
  exact ⟨sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hr)),
    sub_le_self _ (Real.exp_pos _).le⟩

/-- Exact probability under mathlib's Poisson law, not a first-order replacement. -/
theorem poissonMeasure_occupied_real (r : ℝ≥0) :
    (poissonMeasure r).real {n : ℕ | n ≠ 0} = poissonOccupied r := by
  have he : {n : ℕ | n ≠ 0} = ({0} : Set ℕ)ᶜ := by ext n; simp
  rw [he, measureReal_compl (by simp : MeasurableSet ({0} : Set ℕ)),
    ProbabilityTheory.poissonMeasure_real_singleton]
  simp [poissonOccupied,Measure.real]

/-- The exact Bernoulli law obtained by thresholding a Poisson cell. -/
theorem poissonMeasure_bit_real (r : ℝ≥0) (b : Bool) :
    (poissonMeasure r).real {n : ℕ | (decide (n ≠ 0) : Bool) = b} =
      if b then poissonOccupied r else 1-poissonOccupied r := by
  cases b
  · have h : {n : ℕ | (decide (n ≠ 0) : Bool) = false} = {0} := by ext n; simp
    rw [h,ProbabilityTheory.poissonMeasure_real_singleton]
    simp [poissonOccupied]
  · simpa using poissonMeasure_occupied_real r

/-- Exact spatial Trotter bridge parameters coincide with occupied Poisson
cells of rate 2K. At a ghost edge the same statement applies with rate 2v. -/
theorem fkSpatialOpen_eq_poissonOccupied (K : ℝ) (N : ℕ) :
    1 - Real.exp (-2*(K/(N:ℝ))) = poissonOccupied (2*K/N) := by
  unfold poissonOccupied
  congr 2
  ring

private theorem hasDerivAt_tanh_zero_scaled (g : ℝ) :
    HasDerivAt (fun t : ℝ => Real.tanh (g*t)) g 0 := by
  have hc : HasDerivAt (fun t : ℝ => g*t) g 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul g
  have h := ((Real.hasDerivAt_sinh (g*0)).comp 0 hc).div
    ((Real.hasDerivAt_cosh (g*0)).comp 0 hc) (Real.cosh_pos _).ne'
  simp [Function.comp_apply] at h
  rw [show (fun t : ℝ => Real.tanh (g*t)) =
      ((fun t : ℝ => Real.sinh (g*t)) / fun t => Real.cosh (g*t)) by
        funext t; exact Real.tanh_eq_sinh_div_cosh _]
  exact h

private theorem hasDerivAt_poissonOccupied_zero_scaled (g : ℝ) :
    HasDerivAt (fun t : ℝ => poissonOccupied (g*t)) g 0 := by
  have hc : HasDerivAt (fun t : ℝ => g*t) g 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul g
  have h := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hc.neg.exp)
  simp [Pi.neg_apply] at h
  change HasDerivAt ((fun _ : ℝ => 1) - fun x => Real.exp (-(g*x))) g 0 at h
  exact h

/-- The exact mesh temporal death law has tanh(g/N), whereas an occupied
Poisson death cell has 1-exp(-g/N). Their product-coupling defect, summed
over N cells of one column, tends to zero. This is a comparison of the
literal cell parameters, including the time-circle seam. -/
theorem fkDeathRate_total_defect_tendsto (g : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) *
        |Real.tanh (g/((n:ℝ)+1)) - poissonOccupied (g/((n:ℝ)+1))|)
      atTop (𝓝 0) := by
  let q := fun t : ℝ => Real.tanh (g*t) - poissonOccupied (g*t)
  let T := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hq : HasDerivAt q 0 0 := by
    simpa only [q,sub_self,Pi.sub_def] using
      (hasDerivAt_tanh_zero_scaled g).sub (hasDerivAt_poissonOccupied_zero_scaled g)
  have hq0 : q 0 = 0 := by simp [q,poissonOccupied, Real.tanh_eq_sinh_div_cosh]
  have hT : Tendsto T atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa [T,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · change ((n:ℝ)+1)⁻¹ ≠ 0
      positivity
  have ha (n : ℕ) : |(n:ℝ)+1| = (n:ℝ)+1 := abs_of_nonneg (by positivity)
  simpa [Function.comp_def,slope_def_module,T,hq0,q,norm_smul,Real.norm_eq_abs,ha,div_eq_mul_inv,poissonOccupied]
    using (hq.tendsto_slope.comp hT).norm

/-- The total mismatch budget across every temporal cell of a fixed finite
spatial domain vanishes. A ghost column can be omitted entirely, or given
zero death rate. -/
theorem fkDeathRate_finite_domain_defect_tendsto {V : Type*} [Fintype V] (g : V → ℝ) :
    Tendsto (fun n : ℕ => ∑ x : V, ∑ _ : Fin (n+1),
        |Real.tanh (g x/((n:ℝ)+1)) - poissonOccupied (g x/((n:ℝ)+1))|)
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum (s := (Finset.univ : Finset V))
    (fun x _ => fkDeathRate_total_defect_tendsto (g x))
  simpa [nsmul_eq_mul] using h

/-- An occupied cell with two or more marks is genuinely exceptional.
The quadratic bound is enough after summing over the whole circle. -/
theorem poissonMeasure_collision_le (r : ℝ≥0) :
    (poissonMeasure r).real {n : ℕ | 2 ≤ n} ≤ (r:ℝ)^2 := by
  have hei : {n : ℕ | 2 ≤ n} = ({0} ∪ {1} : Set ℕ)ᶜ := by
    ext n
    simp
    omega
  rw [hei,measureReal_compl (by simp : MeasurableSet ({0} ∪ {1} : Set ℕ))]
  rw [measureReal_union (by simp : Disjoint ({0} : Set ℕ) {1}) (by simp : MeasurableSet ({1} : Set ℕ))]
  rw [ProbabilityTheory.poissonMeasure_real_singleton,ProbabilityTheory.poissonMeasure_real_singleton]
  have h : 1 - (r:ℝ) ≤ Real.exp (-(r:ℝ)) := by
    linarith [Real.add_one_le_exp (-(r:ℝ))]
  have hx := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + (r:ℝ) by positivity)
  simp [Measure.real]
  nlinarith

/-- The union bound for a common time grid counts collisions using the
total marked-process rate, so same-bin collisions between different
types of marks are included. The time-count law may be any joint coupling
with the given Poisson cell marginals; independence across time is not
needed for this bound. -/
theorem poissonCircle_collision_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : ℝ≥0) (N : ℕ) (hN : N ≠ 0)
    (count : Fin N → Ω → ℕ) (hc : ∀ j, Measurable (count j))
    (hlaw : ∀ j, μ.map (count j) = poissonMeasure (r/(N:ℝ≥0))) :
    μ.real {ω | ∃ j, 2 ≤ count j ω} ≤ (r:ℝ)^2/N := by
  have h : {ω | ∃ j, 2 ≤ count j ω} = ⋃ j : Fin N, count j ⁻¹' {n : ℕ | 2 ≤ n} := by
    ext ω
    simp
  rw [h]
  apply le_trans (measureReal_iUnion_fintype_le _)
  have hc' (j : Fin N) : μ.real (count j ⁻¹' {n : ℕ | 2 ≤ n}) ≤ ((r:ℝ)/N)^2 := by
    have he : μ.real (count j ⁻¹' {n : ℕ | 2 ≤ n}) =
        (poissonMeasure (r/(N:ℝ≥0))).real {n : ℕ | 2 ≤ n} := by
      rw [← hlaw j,measureReal_def,measureReal_def,
        Measure.map_apply (hc j) (by exact Set.to_countable _ |>.measurableSet)]
    rw [he]
    exact_mod_cast poissonMeasure_collision_le (r/(N:ℝ≥0))
  calc
    _ ≤ ∑ _ : Fin N, ((r:ℝ)/N)^2 := Finset.sum_le_sum (fun i _ => hc' i)
    _ = _ := by
      have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN
      simp [nsmul_eq_mul]
      field_simp

end TFIMCKG
