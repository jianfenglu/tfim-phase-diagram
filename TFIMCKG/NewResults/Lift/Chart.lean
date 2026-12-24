module

public import TFIMCKG.NewResults.Lift.Spans
public import TFIMCKG.NewResults.Currents.Promotion
import TFIMCKG.NewResults.Currents.Coordinates

/-!
# A cut chart for local welding

Appendix J.10.2, pp. 144–145, L5488–5492. Remove the level half a
period away from the contact. Inside the resulting strip the longitudinal
seam is a coboundary. A weld uses two full rods and a path of donor edges
with both ends in the strip.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Fin.NatCast

variable {w n M : ℕ} [NeZero n]

/-- A level opposite the common rod in the longitudinal direction. -/
def cutLevel (z : CylinderVertex w n) : Fin n := z.2 + ((n / 2 : ℕ) : Fin n)

theorem ne_cutLevel (hn : 2 ≤ n) (z : CylinderVertex w n) : z.2 ≠ cutLevel z := by
  intro he
  have h : ((n / 2 : ℕ) : Fin n) = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
  have hv := congrArg Fin.val h
  rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- Both endpoints of a retained mesh bond avoid the excluded level. -/
def InChart (z : CylinderVertex w n)
    (e : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M) : Prop :=
  (graphFKSrc cylinderSrc e).1.2 ≠ cutLevel z ∧ (graphFKDst cylinderDst e).1.2 ≠ cutLevel z

/-- A time-independent correction for the longitudinal seam. -/
def chartPotential (z y : CylinderVertex w n) : Bool := decide (y.2.val < (cutLevel z).val)

/-- The correction changes precisely across the longitudinal seam. -/
theorem chartPotential_edge (z : CylinderVertex w n)
    (e : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M) (he : InChart z e) :
    chartPotential z (graphFKSrc cylinderSrc e).1 =
      (chartPotential z (graphFKDst cylinderDst e).1 ^^ transverseSwap w n M e) := by
  rcases e with ⟨u | ⟨i,j⟩, t⟩ | v
  · exact (Bool.xor_false _).symm
  · have hn : (finRotate n j).val ≠ (cutLevel z).val := Fin.val_ne_iff.mpr he.2
    have hs := SpatialGrid.finRotate_val_add_wrap j
    change decide (j.val < (cutLevel z).val) =
      (decide ((finRotate n j).val < (cutLevel z).val) ^^ SpatialGrid.wrap j)
    cases hj : SpatialGrid.wrap j
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hs
      rw [Bool.xor_false]
      exact decide_eq_decide.mpr (by omega)
    · simp only [hj, ↓reduceIte] at hs
      rw [decide_eq_false (show ¬ j.val < (cutLevel z).val by omega),
        decide_eq_true (show (finRotate n j).val < (cutLevel z).val by omega)]
      rfl
  · exact (Bool.xor_false _).symm

/-- A connected spatial arm starts at the contact rod, stays inside the
chart and spans the width or reaches a level directly beside the cut. -/
def ChartArm (z : CylinderVertex w n) (A : Set (CylinderVertex w n)) : Prop :=
  z ∈ A ∧ (∀ y ∈ A, y.2 ≠ cutLevel z) ∧
  (∀ y ∈ A, fkIntrinsicConnected cylinderSrc cylinderDst
    (fun e => decide (cylinderSrc e ∈ A ∧ cylinderDst e ∈ A)) z y) ∧
  ((∀ i : Fin w, ∃ y ∈ A, y.1 = i) ∨
    ∃ y ∈ A, finRotate n y.2 = cutLevel z ∨ finRotate n (cutLevel z) = y.2)

/-- The donor connects full rods on the two arms by a path in the chart. -/
def Weld (z : CylinderVertex w n) (A B : Set (CylinderVertex w n))
    (U : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, allVertical {a,b} U ∧
    fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (fun e => U e && decide (InChart z e)) (a,0) (b,0)

/-- Enlarging the arms or adding donor edges preserves a given weld. -/
theorem Weld.mono {z : CylinderVertex w n} {A B A' B' : Set (CylinderVertex w n)}
    {U U' : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool}
    (h : Weld z A B U) (hA : A ⊆ A') (hB : B ⊆ B') (hU : U ≤ U') : Weld z A' B' U' := by
  obtain ⟨a,ha,b,hb,hv,hc⟩ := h
  refine ⟨a,hA ha,b,hB hb,fun r hr t =>
    Bool.le_iff_imp.mp (hU _) (hv r hr t),fkIntrinsicConnected_mono ?_ hc⟩
  intro e
  exact Bool.le_iff_imp.mpr fun he => Bool.and_eq_true_iff.mpr
    ⟨Bool.le_iff_imp.mp (hU e) (Bool.and_eq_true_iff.mp he).1, (Bool.and_eq_true_iff.mp he).2⟩

end TFIMCKG
