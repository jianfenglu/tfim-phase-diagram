module
public import TFIMCKG.OrderedPhysicalFourBandAvoidance

/-! Choose the inset square at an exact multiple of eight complete
blocks. The two inner horizontal strips are [t,2t) and [6t,7t)
in block coordinates, and their rotations are vertical. -/
@[expose] public noncomputable section
namespace TFIMCKG

def orderedMeasuredStripScale (L B : ℕ) : ℕ := L/(16*B)

def orderedMeasuredBoardWidth (L B : ℕ) : ℕ := 8*orderedMeasuredStripScale L B

def orderedMeasuredBoardInset (L B : ℕ) : ℕ := (L-B*orderedMeasuredBoardWidth L B)/2

theorem orderedMeasuredFourBand_scale (L B : ℕ) (hB : 0<B) (hL : 32*B≤L) :
    let t := orderedMeasuredStripScale L B
    let q := orderedMeasuredBoardWidth L B
    let o := orderedMeasuredBoardInset L B
    0<t ∧ o+B*q≤L ∧ B*(2*t)+2*(L/1000)≤B*(6*t) ∧ B*q+2*(L/1000)≤L := by
  intro t q o
  have ht : 0<t := Nat.div_pos (by omega) (by omega)
  have hd := Nat.div_mul_le_self L (16*B)
  have hd' := Nat.lt_mul_div_succ L (show 0<16*B by omega)
  have hHi : 16*(B*t)≤L := by
    have he : 16*(B*t)=L/(16*B)*(16*B) := by unfold t orderedMeasuredStripScale; ring
    rwa [he]
  have hLo : L<16*(B*t)+16*B := by
    have he : 16*(B*t)+16*B=(16*B)*(L/(16*B)+1) := by
      unfold t orderedMeasuredStripScale
      ring
    rwa [he]
  have hQ : B*q=8*(B*t) := by change B*(8*t)=8*(B*t); ring
  have hO : o=(L-B*q)/2 := rfl
  have h₂ : B*(2*t)=2*(B*t) := by ring
  have h₆ : B*(6*t)=6*(B*t) := by ring
  refine ⟨ht,by omega,?_,by omega⟩
  rw [h₂,h₆]
  omega

theorem orderedMeasuredFourBand_avoids_ball (L B : ℕ) (hB : 0<B) (hL : 32*B≤L)
    (b : Boundary) (i : Site L) (axis : Bool)
    (paths : Set (Set (OrderedMeasuredBoard (orderedMeasuredBoardWidth L B)))) :
    let t := orderedMeasuredStripScale L B
    let q := orderedMeasuredBoardWidth L B
    let o := orderedMeasuredBoardInset L B
    ∃ j : Bool, ∀ P∈orderedPhysicalBand paths axis (2*t) (6*t) j,
      Disjoint P (orderedTouchedBlocks (orderedMeasuredBlock L B q o) (spinLightConeBall b i (L/1000))) := by
  intro t q o
  have hFit := orderedMeasuredFourBand_scale L B hB hL
  exact orderedPhysicalBand_one_missed L B q o (2*t) (6*t) (L/1000) b i axis paths
    hFit.2.2.1 hFit.2.2.2

end TFIMCKG
