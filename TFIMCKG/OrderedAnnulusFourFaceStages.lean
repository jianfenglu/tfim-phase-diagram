module
public import TFIMCKG.OrderedAnnulusFourFaceExponential

/-! Aggregate every actual radius/window in one fine-mesh
threshold before applying the stopped exploration. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators

theorem orderedAnnulus_four_face_stage_bad_sum
    (B n N a : ℕ) (K g v : ℝ) (hv : 0≤v)
    (j : ℕ → ℕ) (hB : ∀ i, j i≤B) (hR : ∀ i<N, j i≤n)
    (h : ∀ i<N, ∀ᶠ M : ℕ in atTop,
      orderedAnnulusSquareAverage B M K g
        (fun w => if ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) w then 1 else 0) ≤
        ((8*(j i):ℕ):ℝ)*v) :
    ∀ᶠ M : ℕ in atTop,
      (∑ i ∈ Finset.range N, orderedAnnulusSquareAverage B M K g
        (fun w => if ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) w then 1 else 0)) ≤
        (N:ℝ)*(8*(n:ℝ))*v := by
  have hh := orderedAnnulus_finite_mesh_threshold (Finset.range N) _
    (fun i hi => h i (Finset.mem_range.mp hi))
  filter_upwards [hh] with M hM
  calc
    _ ≤ ∑ _ ∈ Finset.range N, (8*(n:ℝ))*v := by
      apply Finset.sum_le_sum
      intro i hi
      have hcast : ((8*(j i):ℕ):ℝ) ≤ 8*(n:ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR i (Finset.mem_range.mp hi)) (by norm_num)
      exact (hM i hi).trans (mul_le_mul_of_nonneg_right hcast hv)
    _ = _ := by simp [mul_assoc]

theorem orderedAnnulus_four_face_stage_bad_physical
    (r : ℕ) (K g u m : ℝ) (hA : 0≤u) (hAK : u<K) (hg : 0<g) (hm : 0<m)
    (hmag : ∀ n h : ℕ, ∀ k ∈ Set.Icc u K, ∀ x (i : ℕ), i≤h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..K, orderedCanonicalLineResponse r K g t) ≤ (2*m^2*(K-u))/8) :
    ∃ A : ℕ, ∃ c C : ℝ, 1≤A ∧ 0<c ∧ 0<C ∧
      ∀ (B n N a : ℕ) (j : ℕ → ℕ) (hB : ∀ i, j i≤B),
      (A+1)*n≤B → (∀ i<N, j i<n ∧ a≤n-j i) → 0<a →
      ∀ᶠ M : ℕ in atTop,
        (∑ i ∈ Finset.range N, orderedAnnulusSquareAverage B M K g
          (fun w => if ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) w then 1 else 0)) ≤
          (N:ℝ)*(8*(n:ℝ))*C*Real.exp (-c*(a:ℝ)) := by
  obtain ⟨A,c,C,hA₀,hc,hC,hF⟩ := orderedAnnulusFourFaceFailure_exponential r K g u m hA hAK hg hm hmag hI
  refine ⟨A,c,C,hA₀,hc,hC,?_⟩
  intro B n N a j hB hFit hRad ha
  let v := C*Real.exp (-c*(a:ℝ))
  have hh := orderedAnnulus_four_face_stage_bad_sum B n N a K g v
    (mul_nonneg hC.le (Real.exp_nonneg _)) j hB (fun i hi => (hRad i hi).1.le)
    (by
      intro i hi
      have hm' : @MeasurableSingletonClass
          (OrderedRectBond (2*B) (B-j i) ⊕ OrderedRectSite (2*B) (B-j i)) ⊤ :=
        @MeasurableSingletonClass.mk _ ⊤ (fun _ => trivial)
      have h := hF B n (j i) a (hB i) ⊤ hm' hFit (hRad i hi).1 ha (hRad i hi).2
      simpa only [v,mul_assoc] using h)
  simpa only [v,mul_assoc] using hh

end TFIMCKG
