module
public import TFIMCKG.OrderedPeriodicPoissonActualLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Uniform physical circle grids integrate any bounded function that
is locally constant off a finite jump set. All samples use the literal
left endpoint <1; the endpoints 0 and 1 carry zero integration mass. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval

private theorem orderedRiemannCell_eq_interval (M : ℕ) (t : ℝ) (h : t ∈ Set.Ico (0:ℝ) 1)
    (j : Fin (M+1)) :
    halfOpenCircleCell M t = j ↔
      t ∈ Set.Ico ((j.val:ℝ)/((M:ℝ)+1)) (((j.val:ℝ)+1)/((M:ℝ)+1)) := by
  have hn : 0 < (M:ℝ)+1 := by positivity
  have hB := (fkTimeBin_bounds (show 0 < M+1 from Nat.succ_pos M) h.1 h.2)
  unfold halfOpenCircleCell
  rw [dite_eq_left h]
  have he : (⟨(fkTimeBin (M+1) t).toNat,by omega⟩ : Fin (M+1)) = j ↔
      fkTimeBin (M+1) t = (j.val:ℤ) := by
    rw [Fin.ext_iff]
    change (fkTimeBin (M+1) t).toNat = j.val ↔ fkTimeBin (M+1) t = (j.val:ℤ)
    omega
  rw [he]
  unfold fkTimeBin
  push_cast
  rw [show (⌊((M:ℝ)+1)*t⌋ : ℤ) = j.val ↔ (j.val:ℤ) ≤ ⌊((M:ℝ)+1)*t⌋ ∧
      ⌊((M:ℝ)+1)*t⌋ < (j.val:ℤ)+1 by omega,
      Int.le_floor,Int.floor_lt,Set.mem_Ico,div_le_iff₀ hn,lt_div_iff₀ hn]
  push_cast
  rw [mul_comm t]

private theorem orderedRiemannCell_tendsto (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun M => orderedWorldlineStepTime M (halfOpenCircleCell M t)) atTop (𝓝 t) := by
  have h (M : ℕ) := (orderedRiemannCell_eq_interval M t ht (halfOpenCircleCell M t)).mp rfl
  have hlow (M : ℕ) : t - 1/((M:ℝ)+1) ≤ orderedWorldlineStepTime M (halfOpenCircleCell M t) := by
    have h₁ := (h M).2
    change t < ((halfOpenCircleCell M t).val+1:ℝ)/((M:ℝ)+1) at h₁
    rw [add_div] at h₁
    unfold orderedWorldlineStepTime
    linarith only [h₁]
  have hhigh (M : ℕ) : orderedWorldlineStepTime M (halfOpenCircleCell M t) ≤ t := (h M).1
  have hT : Tendsto (fun M : ℕ=>t-1/((M:ℝ)+1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x:=t)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hT tendsto_const_nhds hlow hhigh

/-- Values are locally constant off a finite set of physical jump
times. The definition allows different values at the jumps themselves. -/
def OrderedFiniteJump (f : ℝ→ℝ) : Prop :=
  ∃ S : Finset ℝ, ∀ t, t ∉ S → (fun s=>f s) =ᶠ[𝓝 t] fun _=>f t

theorem orderedFiniteJump_mul {f g : ℝ→ℝ} (hf : OrderedFiniteJump f) (hg : OrderedFiniteJump g) :
    OrderedFiniteJump (fun t=>f t*g t) := by
  obtain ⟨S,hS⟩ := hf
  obtain ⟨T,hT⟩ := hg
  refine ⟨S∪T,?_⟩
  intro t ht
  have h₀ : t∉S := fun h=>ht (Finset.mem_union_left _ h)
  have h₁ : t∉T := fun h=>ht (Finset.mem_union_right _ h)
  filter_upwards [hS t h₀,hT t h₁] with s hs ht
  exact congrArg₂ (· * ·) hs ht

theorem orderedFiniteJump_const (x : ℝ) : OrderedFiniteJump (fun _=>x) :=
  ⟨∅,fun _ _=>EventuallyEq.rfl⟩

theorem orderedWorldline_meshAverage_tendsto (f : ℝ→ℝ) (B : ℝ)
    (hB : ∀ t, |f t|≤B) (hJump : OrderedFiniteJump f) :
    Tendsto (fun M : ℕ=> (∑ i : Fin (M+1), f (orderedWorldlineStepTime M i))/((M:ℝ)+1)) atTop
      (𝓝 (∫ t in (0:ℝ)..1,f t)) := by
  let Q (M : ℕ) := fun t=>f (orderedWorldlineStepTime M (halfOpenCircleCell M t))
  have hm (M : ℕ) : Measurable (Q M) :=
    (measurable_of_countable fun i : Fin (M+1)=>f (orderedWorldlineStepTime M i)).comp
      (halfOpenCircleCell_measurable M)
  have hb (M : ℕ) : ∀ᵐ t ∂halfOpenCircleVolume, ‖Q M t‖≤B :=
    ae_of_all _ (fun t=>by rw [Real.norm_eq_abs]; exact hB _)
  obtain ⟨S,hS⟩ := hJump
  have hnull : halfOpenCircleVolume (S : Set ℝ)=0 := by
    have h0 : volume (S : Set ℝ)=0 := S.finite_toSet.countable.measure_zero volume
    exact le_antisymm ((Measure.restrict_le_self _).trans_eq h0) bot_le
  have hgood : ∀ᵐ t ∂halfOpenCircleVolume, t ∉ S := ae_iff.mpr (by simpa using hnull)
  have hsupp : ∀ᵐ t ∂halfOpenCircleVolume, t ∈ Set.Ico (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ico
  have hc : ∀ᵐ t ∂halfOpenCircleVolume, Tendsto (fun M=>Q M t) atTop (𝓝 (f t)) := by
    filter_upwards [hgood,hsupp] with t ht hu
    have he : (fun M=>Q M t) =ᶠ[atTop] fun _=>f t :=
      (orderedRiemannCell_tendsto t hu).eventually (hS t ht)
    exact tendsto_const_nhds.congr' he.symm
  have h := tendsto_integral_filter_of_dominated_convergence (fun _=>B)
    (Eventually.of_forall fun M=>(hm M).aestronglyMeasurable) (Eventually.of_forall hb)
    (integrable_const B) hc
  have hMesh (M : ℕ) :
      (∫t,Q M t ∂halfOpenCircleVolume) =
        (∑ i : Fin (M+1),f (orderedWorldlineStepTime M i))/((M:ℝ)+1) := by
    let F := fun i : Fin (M+1)=>f (orderedWorldlineStepTime M i)
    let μ := halfOpenCircleVolume.map (halfOpenCircleCell M)
    let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
    change (∫t,F (halfOpenCircleCell M t) ∂halfOpenCircleVolume)=_
    rw [← integral_map (halfOpenCircleCell_measurable M).aemeasurable
        (measurable_of_countable F).aestronglyMeasurable,integral_fintype Integrable.of_finite,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [halfOpenCircleCell_mass,smul_eq_mul]
    simp [F,div_eq_mul_inv,mul_comm]
  have hInterval : (∫t,f t ∂halfOpenCircleVolume) = ∫t in (0:ℝ)..1,f t := by
    rw [intervalIntegral.integral_of_le (by norm_num),halfOpenCircleVolume,integral_Ico_eq_integral_Ioc]
  rw [hInterval] at h
  simpa only [hMesh] using h

end TFIMCKG
