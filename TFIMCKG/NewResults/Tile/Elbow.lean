module

public import TFIMCKG.NewResults.Tile.Dichotomy
public import TFIMCKG.NewResults.Tile.Straight
public import TFIMCKG.NewResults.Tile.Embed

/-!
# Straight and elbow weights at arbitrary arm lengths

Appendix J.6.2 and J.8.1, L5184–5198 and L5283–5286. The full
straight graph has four free tiles with their side arms attached.
All comparisons with the cylinder use the same twist at joint three.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open FourTiles
open scoped Classical

theorem FourTiles.oddWeight_div {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    [DecidableEq V] (s d : E → V) (p q : I → V) (J : E → ℝ) (c : I → ℝ) (i : Fin 4) :
    oddWeight s d p q J c i / total s d p q J c =
      (1 - signedRatio (src s q) (dst d p) (coupling J c) (swap i)) / 2 := by
  have he (x : SimonBit) : x ≠ 0 ↔ x = 1 := by
    rcases simonBit_eq_zero_or_one x with rfl | rfl <;> simp
  unfold oddWeight total
  simp_rw [he]
  exact odd_seam_probability _ _ _ _

variable (a b M : ℕ)

theorem plusTileMirror (K g : ℝ) :
    TileMirror (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (plusTileCoupling a b M K g) (plusReflect a b M) (plusFar a b M) :=
  ⟨plusReflect_involutive a b M,
   ⟨plusReflectEdge a b M, plusTileCoupling_reflect a b M K g,
     fun i _ => plusReflect_endpoints a b M i⟩,
   plusFar_reflect a b M,plusReflect_side a b M K g⟩

def plusJoint (K : ℝ) (_ : Fin b × Fin (M+1)) := K / ((M+1:ℕ):ℝ)

theorem plusJoint_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ plusJoint b M K :=
  fun _ => div_nonneg hK (by positivity)

variable [NeZero (a+b+a)] {K g : ℝ}

def plusTotal (K g : ℝ) (straight : Bool) :=
  total (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (plusBottom a b M)
    (if straight then plusTop a b M else plusLeft a b M)
    (plusTileCoupling a b M K g) (plusJoint b M K)

def plusOdd (K g : ℝ) (straight : Bool) :=
  oddWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (plusBottom a b M)
    (if straight then plusTop a b M else plusLeft a b M)
    (plusTileCoupling a b M K g) (plusJoint b M K) 3

def plusSeparated (K g : ℝ) :=
  separated (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (plusBottom a b M) (plusLeft a b M) (plusTileCoupling a b M K g) (plusJoint b M K)

theorem plusTotal_pos (K g : ℝ) (straight : Bool) : 0 < plusTotal a b M K g straight :=
  total_pos _ _ _ _

theorem plus_compare (hK : 0 ≤ K) (hg : 0 < g) :
    plusSeparated a b M K g ≤ plusTotal a b M K g true ∧
    plusTotal a b M K g true ≤ plusTotal a b M K g false ∧
    plusOdd a b M K g true ≤ plusOdd a b M K g false := by
  obtain ⟨hs,ht,ho⟩ := compare_rings (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (plusBottom a b M) (plusLeft a b M) (plusTileCoupling_nonneg a b M hK hg)
    (plusJoint_nonneg b M hK) (plusTileMirror a b M K g) (plusTop a b M)
    (not_plusFar_bottom a b M) (not_plusFar_left a b M) (plusReflect_left a b M)
  exact ⟨hs,ht,ho 3⟩

theorem freeOddProbability_le_straight (hK : 0 ≤ K) (hg : 0 < g) :
    freeOddProbability K g M b (4*(a+b+a)) ≤
      plusOdd a b M K g true / plusTotal a b M K g true := by
  obtain ⟨f,e,hj,he⟩ := straightCylinder_embedding a b M hK hg
  have hs := signedRatio_embedding_le (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (src (graphFKSrc cylinderSrc) (plusTop a b M))
    (dst (graphFKDst cylinderDst) (plusBottom a b M)) f e
    (graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK le_rfl hK))
    (coupling_nonneg (plusTileCoupling_nonneg a b M hK hg) (plusJoint_nonneg b M hK))
    hj (transverseSwap b (4*(a+b+a)) M) (swap 3) he
  rw [plusOdd,plusTotal,oddWeight_div,freeOddProbability,odd_seam_probability]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hs _) zero_le_two

end TFIMCKG
