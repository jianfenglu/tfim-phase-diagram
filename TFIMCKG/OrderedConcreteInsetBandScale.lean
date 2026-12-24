module
public import TFIMCKG.OrderedInsetSquareGeometry
public import TFIMCKG.OrderedFiniteWaveContourEnvelope

/-! An explicit board of whole, inset blocks and four equal-width
bands, with enough seam margin for every fixed comparison collar. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedInsetBandWidth (L B : ℕ) : ℕ := L/(16*B)

theorem orderedInsetConcrete_scale (L B R : ℕ) (hB : 0<B)
    (hL : 32*B≤L) (hR : 8*(R+1)≤L) :
    let w := orderedInsetBandWidth L B
    let q := 4*w
    let o := L/4
    2≤w ∧ B*w+2*(L/1000)≤B*(3*w) ∧ B*q+2*(L/1000)≤L ∧
      R≤o ∧ o+B*q+R<L ∧ L≤32*(B*w) := by
  intro w q o
  have hd : 0<16*B := by positivity
  have hw₂ : 2≤w := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hMod := Nat.mod_lt L hd
  have hSplit := Nat.mod_add_div L (16*B)
  change L%(16*B)+16*B*w=L at hSplit
  rw [mul_assoc] at hSplit
  have hwB : 2*B≤B*w := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left B hw₂
  have hq : B*q=4*(B*w) := by unfold q; ring
  have h3 : B*(3*w)=3*(B*w) := by ring
  rw [hq,h3]
  omega

end TFIMCKG
