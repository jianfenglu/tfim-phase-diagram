module
public import TFIMCKG.OrderedCanonicalStripRemoval
public import TFIMCKG.OrderedCanonicalLineLimit

/-! Finite-strip exponential conclusion with its two remaining
physical suppliers stated on the exact objects. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Interval Topology

section FieldEvent
variable {n h w x₀ : ℕ}
variable [MeasurableSpace ((OrderedRectBond n h ⊕ OrderedFieldRowIndex w) ⊕ (OrderedRectSite n h ⊕ Unit))]
variable [MeasurableSingletonClass ((OrderedRectBond n h ⊕ OrderedFieldRowIndex w) ⊕ (OrderedRectSite n h ⊕ Unit))]

def orderedRectFieldNoCross
    (hw : x₀+w ≤ n) (lo hi : Fin (h+1)) (a b : ℕ)
    (K g t : ℝ) (hK : 0 ≤ K) (hg : 0 ≤ g) (ht : 0 ≤ t) : ℝ :=
  ghostContinuumLineNoCross orderedRectBondSrc orderedRectBondDst (orderedTwoFieldRows hw lo hi)
    (fun _ => K) (fun _ => 1) g (orderedRectStripMask x₀ (x₀+w) a b)
    (fun z => z.2.val = a ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀+w)
    (fun z => z.2.val = b ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀+w)
    t (fun _ => hK) (fun _ => zero_le_one) hg ht

theorem orderedRectFieldNoCross_pos
    (hw : x₀+w ≤ n) (lo hi : Fin (h+1)) (a b : ℕ) (hab : a < b)
    (K g t : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (ht : 0 ≤ t) :
    0 < orderedRectFieldNoCross hw lo hi a b K g t hK hg.le ht := by
  unfold orderedRectFieldNoCross
  apply ghostContinuumLineNoCross_pos _ _ _ _ _ _ _ _ _
  · intro _ h1 h2
    have := h1.1
    have := h2.1
    omega
  · exact hg

private theorem orderedFieldRowsGood_card_le (w r : ℕ) :
    ((orderedFieldRowsGood w r).card : ℝ) ≤ 2 * ((w:ℝ)+1) := by
  have h := Finset.card_le_univ (orderedFieldRowsGood w r)
  simp only [OrderedFieldRowIndex,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  exact_mod_cast h

/-- A pinned-field pressure estimate and the small canonical box fee
give the stated no-field bound on the exact continuum event. -/
theorem orderedTwoFieldStrip_exponential_from_pin_pressure
    {r a b : ℕ} (hw : x₀+w < n) (hx : 0 < x₀) (lo hi : Fin (h+1))
    (hlo : r < lo.val) (hhi : hi.val+r < h)
    (hlab : lo.val+r < a) (hba : a < b) (hbhi : b+r < hi.val)
    (K g u τ : ℝ) (hK : 0 < K) (hg : 0 < g) (hu : 0 ≤ u) (hτ : 0 < τ)
    (hI : (∫ t in (0:ℝ)..u, orderedCanonicalLineResponse r K g t) ≤ τ/8)
    (hWide : (4*(r:ℝ))*u ≤ τ*((w:ℝ)+1)/4)
    (hPin : orderedRectFieldNoCross hw.le lo hi a b K g u hK.le hg.le hu ≤
      Real.exp (-3*τ*((w:ℝ)+1)/4)) :
    orderedRectFieldNoCross hw.le lo hi a b K g 0 hK.le hg.le le_rfl ≤
      Real.exp (-τ*((w:ℝ)+1)/4) := by
  let P₀ := orderedRectFieldNoCross hw.le lo hi a b K g 0 hK.le hg.le le_rfl
  let P₁ := orderedRectFieldNoCross hw.le lo hi a b K g u hK.le hg.le hu
  let I := ∫ t in (0:ℝ)..u, orderedCanonicalLineResponse r K g t
  let N := (orderedFieldRowsGood w r).card
  have hP₀ : 0 < P₀ := orderedRectFieldNoCross_pos hw.le lo hi a b hba K g 0 hK.le hg le_rfl
  have hP₁ : 0 < P₁ := orderedRectFieldNoCross_pos hw.le lo hi a b hba K g u hK.le hg hu
  have hLog : Real.log P₀ - Real.log P₁ ≤ (N:ℝ)*I + (4*(r:ℝ))*u :=
    orderedTwoFieldStrip_log_compare_canonical hw hx lo hi hlo hhi hlab hba hbhi K g u hK hg hu
  have hPLog := Real.strictMonoOn_log.monotoneOn hP₁ (Real.exp_pos _) hPin
  change Real.log P₁ ≤ Real.log (Real.exp (-3*τ*((w:ℝ)+1)/4)) at hPLog
  rw [Real.log_exp] at hPLog
  have hFee : (N:ℝ)*I ≤ τ*((w:ℝ)+1)/4 := by
    calc
      _ ≤ (N:ℝ)*(τ/8) := mul_le_mul_of_nonneg_left hI (by positivity)
      _ ≤ (2*((w:ℝ)+1))*(τ/8) :=
        mul_le_mul_of_nonneg_right (orderedFieldRowsGood_card_le w r) (by positivity)
      _ = _ := by ring
  change P₀ ≤ _
  rw [← Real.exp_log hP₀]
  apply Real.exp_le_exp.mpr
  linarith only [hLog,hPLog,hFee,hWide]

end FieldEvent

/-- Fix the local dimension once, using only the genuine thermodynamic
supplier. All sufficiently wide rectangles then satisfy the required
end-cap budget. -/
theorem exists_orderedCanonicalStrip_fixed_radius (K g u τ : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (hu : 0 ≤ u) (hτ : 0 < τ)
    (hEquilibrium : ∀ t ∈ Set.Ioc (0:ℝ) u,
      Tendsto (fun r => orderedCanonicalLineResponse r K g t) atTop (𝓝 0)) :
    ∃ r w₀ : ℕ, (∫ t in (0:ℝ)..u, orderedCanonicalLineResponse r K g t) ≤ τ/8 ∧
      ∀ w : ℕ, w₀ ≤ w → (4*(r:ℝ))*u ≤ τ*((w:ℝ)+1)/4 := by
  have hT := orderedCanonicalLineResponse_integral_tendsto K g u hK hg hu hEquilibrium
  obtain ⟨r,hr⟩ := (hT.eventually_lt_const (show (0:ℝ) < τ/8 by positivity)).exists
  obtain ⟨w₀,hw₀⟩ := exists_nat_ge (16*(r:ℝ)*u/τ)
  refine ⟨r,w₀,hr.le,?_⟩
  intro w h
  have hreal : (w₀:ℝ) ≤ (w:ℝ) := by exact_mod_cast h
  have hm := (div_le_iff₀ hτ).mp (hw₀.trans hreal)
  nlinarith only [hm,hτ]

end TFIMCKG
