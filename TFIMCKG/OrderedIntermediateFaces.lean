module
public import TFIMCKG.OrderedIntermediateMonotone

/-! Transfer the outgoing-face bill at fixed mesh; compare wires only at the target coupling. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval
set_option maxHeartbeats 1000000

theorem orderedAnnulus_four_face_stage_bad_from_intermediate    (r : ℕ) (K g u v m : ℝ) (hA : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g) (hm : 0<m)
    (hmag : ∀ n h : ℕ, ∀ k ∈ Set.Icc u v, ∀ x (i : ℕ), i≤h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..v, orderedCanonicalLineResponse r v g t) ≤ (2*m^2*(v-u))/8) :
    ∃ A : ℕ, ∃ c C : ℝ, 1≤A ∧ 0<c ∧ 0<C ∧
      ∀ (B n N a : ℕ) (j : ℕ → ℕ) (hB : ∀ i, j i≤B),
      (A+1)*n≤B → (∀ i<N, j i<n ∧ a≤n-j i) → 0<a →
      ∀ᶠ M : ℕ in atTop,
        (∑ i ∈ Finset.range N, orderedAnnulusSquareAverage B M K g
          (fun w => if ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) w then 1 else 0)) ≤
          (N:ℝ)*(8*(n:ℝ))*C*Real.exp (-c*(a:ℝ)) := by
  obtain ⟨A,c,C,hA₀,hc,hC,hF⟩ := orderedAnnulusFourFaceFailure_exponential r v g u m hA huv hg hm hmag hI
  refine ⟨A,c,C,hA₀,hc,hC,?_⟩
  intro B n N a j hB hFit hRad ha
  let q := C*Real.exp (-c*(a:ℝ))
  have hh := orderedAnnulus_four_face_stage_bad_sum B n N a K g q
    (mul_nonneg hC.le (Real.exp_nonneg _)) j hB (fun i hi => (hRad i hi).1.le)
    (by
      intro i hi
      have hm' : @MeasurableSingletonClass
          (OrderedRectBond (2*B) (B-j i) ⊕ OrderedRectSite (2*B) (B-j i)) ⊤ :=
        @MeasurableSingletonClass.mk _ ⊤ (fun _ => trivial)
      have h := hF B n (j i) a (hB i) ⊤ hm' hFit (hRad i hi).1 ha (hRad i hi).2
      filter_upwards [h] with M hM
      exact (orderedAnnulusFourFaces_bad_of_lower_coupling B M n (j i) a (hB i)
        (hA.trans huv.le) hvK hg).trans (by simpa only [q,mul_assoc] using hM))
  simpa only [q,mul_assoc] using hh

theorem orderedAnnulus_wire_bad_face_stage_from_intermediate    (r : ℕ) (K g u v m : ℝ) (hA : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g) (hm : 0<m)
    (hmag : ∀ n h : ℕ, ∀ k ∈ Set.Icc u v, ∀ x (i : ℕ), i≤h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..v, orderedCanonicalLineResponse r v g t) ≤ (2*m^2*(v-u))/8) :
    ∃ A : ℕ, ∃ c C : ℝ, 1≤A ∧ 0<c ∧ 0<C ∧
      ∀ (B n N a : ℕ) (j : ℕ → ℕ) (hB : ∀ i, j i≤B),
      (A+1)*n≤B → (∀ i<N, j i<n ∧ a≤n-j i) → 0<a →
      ∀ᶠ M : ℕ in atTop, ∀ (G : Type) [Fintype G]
        (sW dW : G → OVS B M) (JW : G → ℝ), (∀ f,0<JW f) →
        (∑ i ∈ Finset.range N,
          orderedFKWireSliceAverage (Sum.elim (orderedAnnulusSquareS B M) sW)
            (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
            (fun w => if ¬orderedAnnulusFourFaceGood B n (j i) M a (hB i) w then 1 else 0)) ≤
          (N:ℝ)*(8*(n:ℝ))*C*Real.exp (-c*(a:ℝ)) := by
  obtain ⟨A,c,C,hA₀,hc,hC,h⟩ := orderedAnnulus_four_face_stage_bad_from_intermediate r K g u v m hA huv hvK hg hm hmag hI
  refine ⟨A,c,C,hA₀,hc,hC,?_⟩
  intro B n N a j hB hFit hRad ha
  filter_upwards [h B n N a j hB hFit hRad ha] with M hM
  intro G _ sW dW JW hJW
  exact (Finset.sum_le_sum (fun i _ => orderedAnnulus_wire_bad_faces_free_upper
    B M n (j i) a (hB i) sW dW JW hJW K g (hA.trans (huv.le.trans hvK)) hg)).trans hM

end TFIMCKG
