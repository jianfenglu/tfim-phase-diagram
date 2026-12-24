module
public import TFIMCKG.OrderedCenteredSparseLocalLimits
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-! Uniform local approximation transfers convergence of genuine
finite multitime marginals to the required weighted cylinder integrals.
No convergence of conditional kernels is assumed in this lemma. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical Topology

variable {I : Type} {X : Type}

def OrderedFiniteRationalObservable (F : (I→Bool)→ℝ) : Prop :=
  ∃ S : Finset I,∃ f : (S→Bool)→ℝ,F=fun x=>f (S.restrict x)

def OrderedMultitimeCylinderConvergence (μs : ℕ→Measure (I→Bool)) (μ : Measure (I→Bool)) : Prop :=
  ∀ S : Finset I,∀ f : (S→Bool)→ℝ,
    Tendsto (fun n=>∫x,f (S.restrict x) ∂μs n) atTop (𝓝 (∫x,f (S.restrict x) ∂μ))

theorem orderedFiniteRationalObservable_measurable {F : (I→Bool)→ℝ}
    (h : OrderedFiniteRationalObservable F) : Measurable F := by
  obtain ⟨S,f,rfl⟩ := h
  exact (measurable_of_countable f).comp (Measurable.of_eval (fun i=>measurable_pi_apply i.val))

theorem orderedFiniteRationalObservable_mul {F G : (I→Bool)→ℝ}
    (hF : OrderedFiniteRationalObservable F) (hG : OrderedFiniteRationalObservable G) :
    OrderedFiniteRationalObservable (fun x=>F x*G x) := by
  obtain ⟨S,f,rfl⟩ := hF
  obtain ⟨T,g,rfl⟩ := hG
  let hS : S ⊆ S∪T := Finset.subset_union_left
  let hT : T ⊆ S∪T := Finset.subset_union_right
  exact ⟨S∪T,fun a=>f (fun i=>a ⟨i.val,hS i.property⟩)*g (fun i=>a ⟨i.val,hT i.property⟩),rfl⟩

theorem orderedFiniteRationalObservable_cylinder_ind (A : Set (I→Bool))
    (hA : A∈measurableCylinders (fun _ : I=>Bool)) :
    OrderedFiniteRationalObservable (A.indicator (1 : (I→Bool)→ℝ)) := by
  obtain ⟨S,C,_,rfl⟩ := (mem_measurableCylinders _).mp hA
  exact ⟨S,C.indicator 1,rfl⟩

theorem orderedMultitimeCylinder_setIntegral
    (μs : ℕ→Measure (I→Bool)) (μ : Measure (I→Bool))
    (hConv : OrderedMultitimeCylinderConvergence μs μ)
    (A : Set (I→Bool)) (hA : A∈measurableCylinders (fun _ : I=>Bool))
    (F : (I→Bool)→ℝ) (hF : OrderedFiniteRationalObservable F) :
    Tendsto (fun n=>∫x in A,F x ∂μs n) atTop (𝓝 (∫x in A,F x ∂μ)) := by
  obtain ⟨S,f,hf⟩ := orderedFiniteRationalObservable_mul (orderedFiniteRationalObservable_cylinder_ind A hA) hF
  have hMeas := MeasurableSet.of_mem_measurableCylinders hA
  have he : (fun x=>A.indicator (1 : (I→Bool)→ℝ) x*F x) = A.indicator F := by
    funext x
    by_cases h : x∈A <;> simp [h]
  rw [he] at hf
  have h := hConv S f
  rw [← hf] at h
  simpa only [integral_indicator hMeas] using h

theorem orderedUniformMultitime_approximation_limit
    (L : ℕ→ℝ) (LLim : ℝ) (A : ℕ→ℕ→ℝ) (ALim : ℕ→ℝ)
    (ef eLim : ℕ→ℝ)
    (hA : ∀ M,Tendsto (A M) atTop (𝓝 (ALim M)))
    (hef : Tendsto ef atTop (𝓝 0)) (heLim : Tendsto eLim atTop (𝓝 0))
    (hB : ∀ M,∀ᶠ n in atTop,|L n-A M n|≤ef M)
    (hBLim : ∀ M,|ALim M-LLim|≤eLim M) :
    Tendsto L atTop (𝓝 LLim) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε₂ : 0<ε/3 := by positivity
  have hEF := (Metric.tendsto_nhds.1 hef) (ε/3) hε₂
  have hELim := (Metric.tendsto_nhds.1 heLim) (ε/3) hε₂
  obtain ⟨M,hM₁,hM₂⟩ := (hEF.and hELim).exists
  filter_upwards [(Metric.tendsto_nhds.1 (hA M)) (ε/3) hε₂,hB M] with n hn hb
  rw [Real.dist_eq] at hn hM₁ hM₂ ⊢
  have hh₁ : ef M<ε/3 := (le_abs_self _).trans_lt (by simpa only [sub_zero] using hM₁)
  have hh₂ : eLim M<ε/3 := (le_abs_self _).trans_lt (by simpa only [sub_zero] using hM₂)
  have hTri := (dist_triangle (L n) (A M n) LLim).trans
    (add_le_add le_rfl (dist_triangle (A M n) (ALim M) LLim))
  simp only [Real.dist_eq] at hTri
  linarith [hBLim M]

theorem orderedMultitimeCylinder_approx_setIntegral
    (μs : ℕ→Measure (I→Bool)) (μ : Measure (I→Bool))
    (hConv : OrderedMultitimeCylinderConvergence μs μ)
    (A : Set (I→Bool)) (hA : A∈measurableCylinders (fun _ : I=>Bool))
    (F : (I→Bool)→ℝ) (Fmesh : ℕ→(I→Bool)→ℝ)
    (hMesh : ∀ M,OrderedFiniteRationalObservable (Fmesh M))
    (C CLim : ℝ)
    (hApprox : ∀ M,∀ᶠ n in atTop,
      |(∫x in A,F x ∂μs n)-(∫x in A,Fmesh M x ∂μs n)|≤C/((M:ℝ)+1))
    (hApproxLim : ∀ M,
      |(∫x in A,Fmesh M x ∂μ)-(∫x in A,F x ∂μ)|≤CLim/((M:ℝ)+1)) :
    Tendsto (fun n=>∫x in A,F x ∂μs n) atTop (𝓝 (∫x in A,F x ∂μ)) := by
  have hZero (a : ℝ) : Tendsto (fun M : ℕ=>a/((M:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,one_mul,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul a
  exact orderedUniformMultitime_approximation_limit _ _ _ _ _ _
    (fun M=>orderedMultitimeCylinder_setIntegral μs μ hConv A hA _ (hMesh M))
    (hZero C) (hZero CLim) hApprox hApproxLim

end TFIMCKG
