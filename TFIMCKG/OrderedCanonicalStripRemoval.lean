module
public import TFIMCKG.OrderedCanonicalLineResponse
public import TFIMCKG.OrderedLineField

/-! Canonical d_r version of the line-removal estimate for the exact
finite-volume marked Poisson law. Only the r→∞ equilibrium input
lies outside this finite-volume statement. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval
set_option maxHeartbeats 1600000

section Geometry
variable {n h w r x₀ a b : ℕ}

/-- In a genuinely collared rectangle, every good site has exactly
the original single line plus four faces, including the corner
multiplicities. Only the other row supplies the outer ghost target. -/
theorem orderedTwoFieldCanonicalChart
    (hw : x₀+w < n) (hx : 0 < x₀) (lo hi : Fin (h+1))
    (hlo : r < lo.val) (hhi : hi.val+r < h)
    (hlab : lo.val+r < a) (hba : a < b) (hbhi : b+r < hi.val)
    (K : ℝ) (hK : 0 < K) (j : OrderedFieldRowIndex w) (hj : j ∈ orderedFieldRowsGood w r) :
    ∃ Q : OrderedStripLocalChart orderedRectBondSrc orderedRectBondDst (orderedTwoFieldRows hw.le lo hi)
        (fun _ => K) (orderedRectStripSupport a b) j,
      ∀ g t, 0 < g → Q.quantumResponse g t = orderedCanonicalLineResponse r K g t := by
  let line := orderedTwoFieldRows hw.le lo hi
  let k : OrderedFieldRowIndex w := (!j.1,j.2)
  let xl := (line j).1.val-r
  let yl := (line j).2.val-r
  let P : OrderedRectSite n h → Prop := orderedRectInside xl (xl+2*r) yl (yl+2*r)
  have hgood := (orderedFieldRowsGood_iff j).mp hj
  have hxj : (line j).1.val = x₀+j.2.val := rfl
  have hyj : (line j).2.val = lo.val ∨ (line j).2.val = hi.val := by
    by_cases hj' : j.1 = true <;> simp [line,orderedTwoFieldRows,hj']
  have hxBound : 0 < xl ∧ xl+2*r < n := by
    unfold xl
    rw [hxj]
    omega
  have hyBound : 0 < yl ∧ yl+2*r < h := by
    unfold yl
    rcases hyj with hyj|hyj <;> omega
  have htest : P (line j) := by
    unfold P xl yl orderedRectInside
    omega
  have hout : ¬ P (line k) := by
    unfold P yl orderedRectInside
    by_cases hj' : j.1 = true
    · simp [line,orderedTwoFieldRows,k,hj']
      omega
    · have hf : j.1 = false := Bool.eq_false_of_not_eq_true hj'
      simp [line,orderedTwoFieldRows,k,hf]
      omega
  have hsep (z : OrderedRectSite n h) (hz : P z) : ¬ orderedRectStripSupport a b z := by
    unfold P yl orderedRectInside at hz
    unfold orderedRectStripSupport
    rcases hyj with hyj|hyj <;> omega
  let Q := orderedRectPhysicalChart line j k K hK (orderedRectStripSupport a b)
    xl (xl+2*r) yl (yl+2*r) hxBound.1 hyBound.1 htest hout hsep
  refine ⟨Q,?_⟩
  intro g t hg
  let el := orderedCanonicalLineEquiv hw.le lo hi hlo hlab hba hbhi j hj
  apply orderedRectPhysicalChart_response_canonical line j k K g t hK hg
    (orderedRectStripSupport a b) hxBound.1 hyBound.1 hxBound.2 hyBound.2 htest hout hsep el
  · intro u
    apply Prod.ext <;> apply Fin.ext
    · change xl+u.val = x₀+(j.2.val-r+u.val)
      unfold xl
      rw [hxj]
      omega
    · change yl+r = (line j).2.val
      unfold yl
      omega
  · apply Prod.ext <;> apply Fin.ext
    · change xl+r = (line j).1.val
      unfold xl
      omega
    · change yl+r = (line j).2.val
      unfold yl
      omega

section Main
variable [MeasurableSpace ((OrderedRectBond n h ⊕ OrderedFieldRowIndex w) ⊕ (OrderedRectSite n h ⊕ Unit))]
variable [MeasurableSingletonClass ((OrderedRectBond n h ⊕ OrderedFieldRowIndex w) ⊕ (OrderedRectSite n h ⊕ Unit))]

/-- Exact canonical d_r fee and literal exception cardinality. This
is the finite-rectangle integrated inequality used before the
infinite-volume d_r(s)→0 limit in the manuscript. -/
theorem orderedTwoFieldStrip_log_compare_canonical
    (hw : x₀+w < n) (hx : 0 < x₀) (lo hi : Fin (h+1))
    (hlo : r < lo.val) (hhi : hi.val+r < h)
    (hlab : lo.val+r < a) (hba : a < b) (hbhi : b+r < hi.val)
    (K g u : ℝ) (hK : 0 < K) (hg : 0 < g) (hu : 0 ≤ u) :
    let s := @orderedRectBondSrc n h
    let d := @orderedRectBondDst n h
    let hJ := fun _ : OrderedRectBond n h => hK.le
    let hD := fun _ : OrderedFieldRowIndex w => zero_le_one (α := ℝ)
    let line := orderedTwoFieldRows hw.le lo hi
    let m := @orderedRectStripMask n h x₀ (x₀+w) a b
    let A : OrderedRectSite n h → Prop := fun z => z.2.val = a ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀+w
    let B : OrderedRectSite n h → Prop := fun z => z.2.val = b ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀+w
    let good := orderedFieldRowsGood w r
    Real.log (ghostContinuumLineNoCross s d line (fun _ => K) (fun _ => 1) g m A B 0 hJ hD hg.le le_rfl) -
      Real.log (ghostContinuumLineNoCross s d line (fun _ => K) (fun _ => 1) g m A B u hJ hD hg.le hu) ≤
      (good.card : ℝ)*(∫ t in (0:ℝ)..u, orderedCanonicalLineResponse r K g t) + (4*(r:ℝ))*u := by
  dsimp only
  let good := orderedFieldRowsGood w r
  have hChart (j) (hj : j ∈ good) := orderedTwoFieldCanonicalChart hw hx lo hi
    hlo hhi hlab hba hbhi K hK j hj
  let Q (j) (hj : j ∈ good) := (hChart j hj).choose
  have hQ (j) (hj : j ∈ good) (t) : (Q j hj).quantumResponse g t = orderedCanonicalLineResponse r K g t :=
    (hChart j hj).choose_spec g t hg
  have h0 := orderedGhostPhysicalContinuum_log_compare (@orderedRectBondSrc n h) (@orderedRectBondDst n h)
    (orderedTwoFieldRows hw.le lo hi) (fun _ => K) g (orderedRectStripMask x₀ (x₀+w) a b)
    (fun z => z.2.val = a ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀+w)
    (fun z => z.2.val = b ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀+w) (orderedRectStripSupport a b)
    (fun _ h1 h2 => by have := h1.1; have := h2.1; omega) (fun _ => hK.le) hg
    (fun _ h1 => ⟨h1.1.ge,h1.1.le.trans hba.le⟩)
    (fun e ha => by
      have he : orderedRectInside x₀ (x₀+w) a b (orderedRectBondSrc e) ∧
        orderedRectInside x₀ (x₀+w) a b (orderedRectBondDst e) := of_decide_eq_true ha
      exact ⟨he.1.2.2,he.2.2.2⟩) u hu good Q
  apply h0.trans
  have hr : ((Fintype.card (OrderedFieldRowIndex w)-good.card : ℕ) : ℝ) ≤ 4*(r:ℝ) :=
    by exact_mod_cast orderedFieldRowsBad_card_le w r
  calc
    _ = (good.card : ℝ)*(∫ t in (0:ℝ)..u, orderedCanonicalLineResponse r K g t) +
        ((Fintype.card (OrderedFieldRowIndex w)-good.card : ℕ) : ℝ)*u := by
      congr 1
      rw [← nsmul_eq_mul,← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro j hj
      apply intervalIntegral.integral_congr
      intro t _
      simp [hj,hQ j hj t]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hr hu) _

end Main
end Geometry
end TFIMCKG
