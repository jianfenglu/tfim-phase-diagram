module
public import TFIMCKG.OrderedCollaredStripComparison

/-! End-to-end finite-volume intrinsic strip estimate, with honest
equilibrium magnetization and canonical line-limit inputs only. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical Interval

variable {n h N H x₀ y₀ r : ℕ}
variable [MeasurableSpace (RectPinEdge n (h+1) ⊕ RectPinVertex n (h+1))]
variable [MeasurableSingletonClass (RectPinEdge n (h+1) ⊕ RectPinVertex n (h+1))]
variable [MeasurableSpace ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit))]
variable [MeasurableSingletonClass ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit))]
variable [MeasurableSpace ((OrderedRectBond N H ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite N H ⊕ Unit))]
variable [MeasurableSingletonClass ((OrderedRectBond N H ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite N H ⊕ Unit))]

/-- The pressure from the genuine hard-pinned box supplies the literal
finite-field comparison in the free collared ambient graph. -/
theorem orderedCollaredFieldNoCross_le_pressure (hx : x₀+n ≤ N) (hy : y₀+h ≤ H)
    (p q : ℕ) (hpq : p < q) (hq : q ≤ h) (K g a m : ℝ)
    (hA : 0 ≤ a) (hAK : a ≤ K) (hg : 0 < g) (hm : 0 < m)
    (hmag : ∀ k ∈ Set.Icc a K, ∀ x (i : ℕ), i ≤ (h+1)+1 →
      m < rectPinMean n (h+1) k g (rectPinColumn n (h+1) x i)) :
    orderedRectFieldNoCross hx (orderedOffsetLowerRow hy) (orderedOffsetUpperRow hy)
      (y₀+p) (y₀+q) K g K (hA.trans hAK) hg.le (hA.trans hAK) ≤
      Real.exp (4 * |K| *((h+1:ℕ):ℝ)-2*((n:ℝ)+1)*m^2*(K-a)) := by
  have hK := hA.trans hAK
  have hc := orderedCollaredNoCross_le_core hx hy p q hpq.le hq K g K hK hg hK
  rw [← orderedPinnedRectContinuum_eq_two_fields p q hpq.le hq K g hK hg] at hc
  exact hc.trans (rectPoissonCutNoCross_le_exp n (h+1) (p+1) (q+1) g hg
    hA hAK (by omega) (by omega) m hm hmag)

/-- The complete finite-box pressure/remove-fields bridge for the
actual intrinsic strip failure. The supplied finite equilibrium
magnetization lower bound and small integral are named explicitly. -/
theorem orderedCollaredIntrinsicStrip_exponential (hx : x₀+n < N) (hx₀ : 0 < x₀)
    (hy : y₀+h+r < H) (hy₀ : r < y₀)
    (p q : ℕ) (hp : r < p) (hpq : p < q) (hq : q+r < h)
    (K g a m : ℝ) (hA : 0 ≤ a) (hAK : a < K) (hg : 0 < g) (hm : 0 < m)
    (hmag : ∀ k ∈ Set.Icc a K, ∀ x (i : ℕ), i ≤ (h+1)+1 →
      m < rectPinMean n (h+1) k g (rectPinColumn n (h+1) x i))
    (hI : (∫ t in (0:ℝ)..K, orderedCanonicalLineResponse r K g t) ≤ (2*m^2*(K-a))/8)
    (hSide : 4*K*((h+1:ℕ):ℝ) ≤ (2*m^2*(K-a))*((n:ℝ)+1)/4)
    (hWide : (4*(r:ℝ))*K ≤ (2*m^2*(K-a))*((n:ℝ)+1)/4) :
    let hy' : y₀+h ≤ H := by omega
    orderedRectFieldNoCross hx.le (orderedOffsetLowerRow hy') (orderedOffsetUpperRow hy')
      (y₀+p) (y₀+q) K g 0 (hA.trans hAK.le) hg.le le_rfl ≤
      Real.exp (-(2*m^2*(K-a))*((n:ℝ)+1)/4) := by
  dsimp only
  let hy' : y₀+h ≤ H := by omega
  let τ := 2*m^2*(K-a)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hK : 0 < K := hA.trans_lt hAK
  have hP := orderedCollaredFieldNoCross_le_pressure hx.le hy' p q hpq (by omega) K g a m hA hAK.le hg hm hmag
  have hP' : orderedRectFieldNoCross hx.le (orderedOffsetLowerRow hy') (orderedOffsetUpperRow hy')
      (y₀+p) (y₀+q) K g K hK.le hg.le hK.le ≤ Real.exp (-3*τ*((n:ℝ)+1)/4) := by
    apply hP.trans
    rw [abs_of_nonneg hK.le]
    apply Real.exp_le_exp.mpr
    dsimp only [τ]
    linarith only [hSide]
  exact orderedTwoFieldStrip_exponential_from_pin_pressure hx hx₀
    (orderedOffsetLowerRow hy') (orderedOffsetUpperRow hy')
    hy₀ hy (by change y₀+r < y₀+p; omega) (by omega) (by change y₀+q+r < y₀+h; omega)
    K g K τ hK hg hK.le hτ hI hWide hP'

end TFIMCKG
