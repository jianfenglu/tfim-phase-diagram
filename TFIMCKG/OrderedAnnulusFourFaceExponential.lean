module
public import TFIMCKG.OrderedAnnulusFourFaceRate
public import TFIMCKG.OrderedAnnulusOuterFaceChart

/-! Instantiate the physical all-face good-profile failure
using the collared strip supplier. The ambient scale depends
only on the equilibrium strip supplier, not on D or p. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators

theorem orderedAnnulusFourFaceFailure_exponential
    (r : ℕ) (K g u m : ℝ) (hA : 0≤u) (hAK : u<K) (hg : 0<g) (hm : 0<m)
    (hmag : ∀ n h : ℕ, ∀ k ∈ Set.Icc u K, ∀ x (i : ℕ), i≤h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..K, orderedCanonicalLineResponse r K g t) ≤ (2*m^2*(K-u))/8) :
    ∃ A : ℕ, ∃ c C : ℝ, 1≤A ∧ 0<c ∧ 0<C ∧
      ∀ (B n j a : ℕ) (hB : j≤B)
        (μ : MeasurableSpace (OrderedRectBond (2*B) (B-j) ⊕ OrderedRectSite (2*B) (B-j)))
        (_ : @MeasurableSingletonClass (OrderedRectBond (2*B) (B-j) ⊕ OrderedRectSite (2*B) (B-j)) μ),
        (A+1)*n≤B → j<n → 0<a → a≤n-j →
        ∀ᶠ M : ℕ in atTop,
          orderedAnnulusSquareAverage B M K g
            (fun w => if ¬orderedAnnulusFourFaceGood B n j M a hB w then 1 else 0) ≤
            ((8*j:ℕ):ℝ)*C*Real.exp (-c*(a:ℝ)) := by
  obtain ⟨A,c,C,hA₀,hc,hRef⟩ := orderedFKRectFreeFace_exponential r K g u m hA hAK hg hm hmag hI
  let C' := max C 1 + 1
  have hC' : 0<C' := by unfold C'; linarith only [le_max_right C (1:ℝ)]
  refine ⟨A,c,C',hA₀,hc,hC',?_⟩
  intro B n j a hB μ hμ hFit hj ha ha'
  let := μ
  let := hμ
  let q := C'*Real.exp (-c*(a:ℝ))
  have hC : C<C' := by unfold C'; linarith only [le_max_left C (1:ℝ)]
  have hh := orderedAnnulusFourFaceFailure_eventually B n j a hB K g q (hA.trans hAK.le) hg
    (mul_nonneg hC'.le (Real.exp_nonneg _)) (by
      intro i hi
      have hWin := (Finset.mem_filter.mp (Finset.mem_product.mp hi).2).2
      obtain ⟨hl,hr⟩ := orderedAnnulusFaceLeft_bounds B j a i.2 hB ha hWin.1 hWin.2
      obtain ⟨hL,hR,hH⟩ := orderedAnnulusOuterFace_fit A B n j a (orderedAnnulusFaceLeft B j a i.2)
        hFit hj ha hl hr
      have he := hRef (2*B) (B-j) (n-j) a (orderedAnnulusFaceLeft B j a i.2) μ hμ ha ha' hL hR hH
      exact he.trans_lt (mul_lt_mul_of_pos_right hC (Real.exp_pos _)))
  filter_upwards [hh] with M hM
  simpa only [q,mul_assoc] using hM

end TFIMCKG
