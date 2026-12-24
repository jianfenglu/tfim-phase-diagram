module
public import TFIMCKG.OrderedRectLocalChart

/-! Two actual field rows on both sides of an intrinsic strip. The
closed-row comparison holds on every finite open rectangle, with an
explicit end-column fee of at most four times the local box radius. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators Interval

abbrev OrderedFieldRowIndex (w : ℕ) := Bool × Fin (w+1)

def orderedTwoFieldRows {n h w x₀ : ℕ} (hw : x₀+w ≤ n) (lo hi : Fin (h+1))
    (j : OrderedFieldRowIndex w) : OrderedRectSite n h :=
  (⟨x₀+j.2.val,by have := j.2.isLt; omega⟩, if j.1 then hi else lo)

def orderedFieldRowsGood (w r : ℕ) : Finset (OrderedFieldRowIndex w) :=
  Finset.univ.filter (fun j => r ≤ j.2.val ∧ j.2.val+r ≤ w)

theorem orderedFieldRowsGood_iff {w r : ℕ} (j : OrderedFieldRowIndex w) :
    j ∈ orderedFieldRowsGood w r ↔ r ≤ j.2.val ∧ j.2.val+r ≤ w := by
  simp [orderedFieldRowsGood]

theorem orderedFieldRowsBad_card_le (w r : ℕ) :
    Fintype.card (OrderedFieldRowIndex w) - (orderedFieldRowsGood w r).card ≤ 4*r := by
  let P := fun j : OrderedFieldRowIndex w => j ∈ orderedFieldRowsGood w r
  let Bad := {j // ¬ P j}
  have hcut (j : Bad) : j.1.2.val < r ∨ w-j.1.2.val < r := by
    have hh := j.2
    change j.1 ∉ orderedFieldRowsGood w r at hh
    rw [orderedFieldRowsGood_iff] at hh
    have hmax := j.1.2.isLt
    omega
  let f (j : Bad) : Bool × Bool × Fin r :=
    if h : j.1.2.val < r then (j.1.1,false,⟨j.1.2.val,h⟩)
    else (j.1.1,true,⟨w-j.1.2.val,(hcut j).resolve_left h⟩)
  have hf : Function.Injective f := by
    intro a b he
    have hColor := congrArg (fun z : Bool × Bool × Fin r => z.1) he
    have hSide := congrArg (fun z : Bool × Bool × Fin r => z.2.1) he
    have hColumn := congrArg (fun z : Bool × Bool × Fin r => z.2.2.val) he
    have ha := a.1.2.isLt
    have hb := b.1.2.isLt
    apply Subtype.ext
    apply Prod.ext
    · unfold f at hColor
      split_ifs at hColor <;> exact hColor
    · apply Fin.ext
      by_cases h₁ : a.1.2.val < r <;> by_cases h₂ : b.1.2.val < r
      · simpa [f,h₁,h₂] using hColumn
      · simp [f,h₁,h₂] at hSide
      · simp [f,h₁,h₂] at hSide
      · have he' : w-a.1.2.val = w-b.1.2.val := by simpa [f,h₁,h₂] using hColumn
        omega
  have hc : Fintype.card Bad ≤ Fintype.card (Bool × Bool × Fin r) :=
    Fintype.card_le_of_injective f hf
  have hcard : Fintype.card Bad = Fintype.card (OrderedFieldRowIndex w) - (orderedFieldRowsGood w r).card := by
    change Fintype.card {j : OrderedFieldRowIndex w // j ∉ orderedFieldRowsGood w r} = _
    exact Fintype.card_subtype_compl (fun j => j ∈ orderedFieldRowsGood w r) |>.trans (by
      rw [Fintype.card_coe])
  rw [hcard] at hc
  norm_num [OrderedFieldRowIndex,Fintype.card_prod] at hc ⊢
  omega

def orderedRectStripSupport {n h : ℕ} (a b : ℕ) (x : OrderedRectSite n h) : Prop :=
  a ≤ x.2.val ∧ x.2.val ≤ b

def orderedRectStripMask {n h : ℕ} (xL xR a b : ℕ) (e : OrderedRectBond n h) : Bool :=
  decide (orderedRectInside xL xR a b (orderedRectBondSrc e) ∧
    orderedRectInside xL xR a b (orderedRectBondDst e))

/-- Choosing any good column constructs the exact physical chart
around that field site, with a positive field target on the other row.
The radius-r box is entirely outside the support of the tested strip. -/
def orderedTwoFieldStripChart {n h w r x₀ a b : ℕ}
    (hw : x₀+w ≤ n) (hx : 0 < x₀) (lo hi : Fin (h+1))
    (hlo : r < lo.val) (hlab : lo.val+r < a) (hba : a < b) (hbhi : b+r < hi.val)
    (K : ℝ) (hK : 0 < K) (j : OrderedFieldRowIndex w) (hj : j ∈ orderedFieldRowsGood w r) :
    OrderedStripLocalChart orderedRectBondSrc orderedRectBondDst (orderedTwoFieldRows hw lo hi)
      (fun _ => K) (orderedRectStripSupport a b) j := by
  let line := orderedTwoFieldRows hw lo hi
  let q := line j
  let k : OrderedFieldRowIndex w := (!j.1,j.2)
  have hgood := (orderedFieldRowsGood_iff j).mp hj
  have hx0 : q.1.val = x₀+j.2.val := rfl
  let xl := q.1.val-r
  let xr := q.1.val+r
  let yl := q.2.val-r
  let yr := q.2.val+r
  have hxl : 0 < xl := by dsimp [xl]; omega
  have hyl : 0 < yl := by
    unfold yl q line orderedTwoFieldRows
    cases j.1 <;> simp <;> omega
  have htest : orderedRectInside xl xr yl yr q := by
    unfold orderedRectInside xl xr yl yr
    omega
  have hout : ¬ orderedRectInside xl xr yl yr (line k) := by
    unfold orderedRectInside yl yr q line orderedTwoFieldRows k
    cases j.1 <;> simp <;> omega
  have hsep (z : OrderedRectSite n h) (hz : orderedRectInside xl xr yl yr z) :
      ¬ orderedRectStripSupport a b z := by
    have hq : q.2.val = lo.val ∨ q.2.val = hi.val := by
      by_cases h : j.1 = true <;> simp [q,line,orderedTwoFieldRows,h]
    unfold orderedRectInside yl yr at hz
    unfold orderedRectStripSupport
    rcases hq with hq|hq <;> omega
  exact orderedRectPhysicalChart line j k K hK (orderedRectStripSupport a b)
    xl xr yl yr hxl hyl htest hout hsep

section Comparison
variable {n h w r x₀ a b : ℕ}
variable [MeasurableSpace ((OrderedRectBond n h ⊕ OrderedFieldRowIndex w) ⊕ (OrderedRectSite n h ⊕ Unit))]
variable [MeasurableSingletonClass ((OrderedRectBond n h ⊕ OrderedFieldRowIndex w) ⊕ (OrderedRectSite n h ⊕ Unit))]

/-- The exact two-row line-removal inequality, with no box/wiring
hypotheses or discretization error, on the literal rectangular FK law.
The geometric margins state which strip is separated from the rows. -/
theorem orderedTwoFieldStrip_log_compare
    (hw : x₀+w ≤ n) (hx : 0 < x₀) (lo hi : Fin (h+1))
    (hlo : r < lo.val) (hlab : lo.val+r < a) (hba : a < b) (hbhi : b+r < hi.val)
    (K g u : ℝ) (hK : 0 < K) (hg : 0 < g) (hu : 0 ≤ u) :
    let s := @orderedRectBondSrc n h
    let d := @orderedRectBondDst n h
    let hJ := fun _ : OrderedRectBond n h => hK.le
    let hD := fun _ : OrderedFieldRowIndex w => zero_le_one (α := ℝ)
    let line := orderedTwoFieldRows hw lo hi
    let m := @orderedRectStripMask n h x₀ (x₀+w) a b
    let A : OrderedRectSite n h → Prop := fun z => z.2.val = a ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀+w
    let B : OrderedRectSite n h → Prop := fun z => z.2.val = b ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀+w
    let good := orderedFieldRowsGood w r
    let Q := orderedTwoFieldStripChart hw hx lo hi hlo hlab hba hbhi K hK
    Real.log (ghostContinuumLineNoCross s d line (fun _ => K) (fun _ => 1) g m A B 0 hJ hD hg.le le_rfl) -
      Real.log (ghostContinuumLineNoCross s d line (fun _ => K) (fun _ => 1) g m A B u hJ hD hg.le hu) ≤
      (∑ j ∈ good, ∫ t in (0:ℝ)..u, if hj : j ∈ good then (Q j hj).quantumResponse g t else 0) +
        (4*(r:ℝ))*u := by
  dsimp only
  have h0 := orderedGhostPhysicalContinuum_log_compare (@orderedRectBondSrc n h) (@orderedRectBondDst n h)
    (orderedTwoFieldRows hw lo hi) (fun _ => K) g (orderedRectStripMask x₀ (x₀+w) a b)
    (fun z => z.2.val = a ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀+w)
    (fun z => z.2.val = b ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀+w) (orderedRectStripSupport a b)
    (fun _ h1 h2 => by have := h1.1; have := h2.1; omega) (fun _ => hK.le) hg
    (fun _ h1 => ⟨h1.1.ge,h1.1.le.trans hba.le⟩)
    (fun e ha => by
      have he : orderedRectInside x₀ (x₀+w) a b (orderedRectBondSrc e) ∧
        orderedRectInside x₀ (x₀+w) a b (orderedRectBondDst e) := of_decide_eq_true ha
      exact ⟨he.1.2.2,he.2.2.2⟩) u hu (orderedFieldRowsGood w r)
    (orderedTwoFieldStripChart hw hx lo hi hlo hlab hba hbhi K hK)
  apply h0.trans
  have hr : ((Fintype.card (OrderedFieldRowIndex w) - (orderedFieldRowsGood w r).card : ℕ) : ℝ) ≤
      4 * (r:ℝ) := by exact_mod_cast orderedFieldRowsBad_card_le w r
  let total : ℝ := ∑ j ∈ orderedFieldRowsGood w r, ∫ t in (0:ℝ)..u,
    if hj : j ∈ orderedFieldRowsGood w r then
      (orderedTwoFieldStripChart hw hx lo hi hlo hlab hba hbhi K hK j hj).quantumResponse g t else 0
  calc
    _ = total + ((Fintype.card (OrderedFieldRowIndex w) - (orderedFieldRowsGood w r).card : ℕ) : ℝ)*u := by
      unfold total
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      apply intervalIntegral.integral_congr
      intro t _
      simp [hj]
    _ ≤ total + (4*(r:ℝ))*u := add_le_add_right (mul_le_mul_of_nonneg_right hr hu) total

end Comparison
end TFIMCKG
