module

public import TFIMCKG.NewResults.Seams.Split
public import TFIMCKG.NewResults.Seams.Switch
public import TFIMCKG.NewResults.Surface.Thermal

/-!
# Two row seams on the space-time torus

Appendix J.5, L5151–5159. The free heights can be unequal and the
periodic circumference is arbitrary. Passing to the thermal ratio
does not require coupling the countable probability spaces at
different time discretizations.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter Topology
open scoped Classical

theorem bondSeamInteraction_horizontalRowSeam (K g : ℝ) (M w d b : ℕ) (hd : 1 ≤ d) :
    bondSeamInteraction (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g)
      (horizontalRowSeam w (d+b) M d) (horizontalRowSeam w (d+b) M (d+b)) =
    cylinderLogZ K g K K M w (d+b) +
      (cylinderLogZ K g K 0 M w d + cylinderLogZ K g K 0 M w b) -
        2 * cylinderLogZ K g K 0 M w (d+b) := by
  rw [bondSeamInteraction,fieldLogZ_horizontalRowSeam_union,fieldLogZ_horizontalRowSeam_last,
    fieldLogZ_horizontalRowSeam K g M w (d+b) d hd (by omega),two_mul]
  rfl

theorem bondSeamInteraction_square (K g : ℝ) (M : ℕ) {L d : ℕ} (hd : 1 ≤ d) (hdl : d < L) :
    bondSeamInteraction (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g)
      (horizontalRowSeam L L M d) (horizontalRowSeam L L M L) =
      seamDeletionInteraction K g M L d := by
  have he := bondSeamInteraction_horizontalRowSeam K g M L d (L-d) hd
  rw [Nat.add_sub_of_le hdl.le,← add_assoc] at he
  exact he

/-- Probability of component-even B marks under the two specified integer laws. -/
def horizontalSeamProbability (K g : ℝ) (M w h d : ℕ) :=
  let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := h))
  let t := graphFKDst (M := M) (cylinderDst (w := w) (h := h))
  let J := graphFKCoupling (V := CylinderVertex w h) M (cylinderCoupling (w := w) (h := h) K K K) g
  let A := horizontalRowSeam w h M d
  let B := horizontalRowSeam w h M h
  let J' := fun e => if e ∈ A ∪ B then 0 else J e
  (∑' N : (_ → ℕ) × (_ → ℕ),
    neutralCurrentMass s t J N.1 * neutralCurrentMass s t J' N.2 *
      (if seamComponentsEven s t A B N.1 N.2 then 1 else 0)) /
    (neutralCurrentZ s t J * neutralCurrentZ s t J')

theorem horizontalSeamProbability_eq (K g : ℝ) (M w : ℕ) {d b : ℕ}
    (hd : 1 ≤ d) (hb : 1 ≤ b) :
    horizontalSeamProbability K g M w (d+b) d =
      Real.exp (-(cylinderLogZ K g K K M w (d+b) +
        (cylinderLogZ K g K 0 M w d + cylinderLogZ K g K 0 M w b) -
          2 * cylinderLogZ K g K 0 M w (d+b))) := by
  rw [← bondSeamInteraction_horizontalRowSeam K g M w d b hd]
  exact neutralCurrent_pair_component_even _ _ _ _ _
    (horizontalRowSeam_disjoint _ _ _ (by omega))

theorem horizontalSeamProbability_tendsto (K g : ℝ) (hg : 0 < g) (w : ℕ) {d b : ℕ}
    (hd : 1 ≤ d) (hb : 1 ≤ b) :
    Tendsto (fun M => horizontalSeamProbability K g M w (d+b) d) atTop
      (𝓝 (Real.exp (-(thermalCylinderLogZ K g K K w (d+b) +
        (thermalCylinderLogZ K g K 0 w d + thermalCylinderLogZ K g K 0 w b) -
          2 * thermalCylinderLogZ K g K 0 w (d+b))))) := by
  refine ((((cylinderLogZ_tendsto K g K K hg w (d+b)).add
    ((cylinderLogZ_tendsto K g K 0 hg w d).add
      (cylinderLogZ_tendsto K g K 0 hg w b))).sub
        ((cylinderLogZ_tendsto K g K 0 hg w (d+b)).const_mul 2)).neg.rexp).congr fun M => ?_
  rw [horizontalSeamProbability_eq K g M w hd hb,Nat.cast_add]
  congr 1
  ring

end TFIMCKG
