module

public import TFIMCKG.NewResults.Blocks.Exchange

/-!
# Integrating out the overlap

In Appendix K.4.2 (L5662) the cross ratio is tested after summation
over the overlap. Working with full arrays avoids reindexing each
conditioning fiber. Its common multiplicity cancels from the ratio.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]

/-- Sum over all remaining values on T, with the same extension
multiplicity for every fixed assignment off T. -/
def blockPartition (w : (I → Y) → ℝ) (T : Finset I) (x : I → Y) :=
  ∑ z, w (T.piecewise z x)

variable {S U V T : Finset I} {w : (I → Y) → ℝ} {D : ℝ}

theorem blockPartition_pos (hw : ∀ z, 0 < w z) (T : Finset I) (x : I → Y) :
    0 < blockPartition w T x := by
  let _ : Nonempty (I → Y) := ⟨x⟩
  exact Finset.sum_pos (fun _ _ => hw _) Finset.univ_nonempty

variable [DecidableEq Y]

theorem blockMass_partition (hU : Disjoint U T) (hV : Disjoint V T)
    (w : (I → Y) → ℝ) (a : ↥U → Y) (b : ↥V → Y) :
    blockMass (blockPartition w T) U.restrict V.restrict a b =
      (Fintype.card (I → Y) : ℝ) * blockMass w U.restrict V.restrict a b := by
  let F (x : I → Y) := if U.restrict x = a ∧ V.restrict x = b then w x else 0
  change _ = _ * ∑ x, F x
  rw [← sum_block_resample T F]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hu (y : I → Y) : U.restrict (T.piecewise y x) = U.restrict x := by
    funext i
    exact T.piecewise_eq_of_notMem _ _ (Finset.disjoint_left.mp hU i.property)
  have hv (y : I → Y) : V.restrict (T.piecewise y x) = V.restrict x := by
    funext i
    exact T.piecewise_eq_of_notMem _ _ (Finset.disjoint_left.mp hV i.property)
  simp only [F,hu,hv,blockPartition]
  split <;> simp_all

theorem blockCross_of_partition (hd : Disjoint U V) (hU : Disjoint U T) (hV : Disjoint V T)
    (h : ∀ η x y : I → Y,
      let W := blockPartition (fun z => w (S.piecewise z η)) T
      W x * W y ≤ D * W (U.piecewise y x) * W (U.piecewise x y)) :
    BlockCross w S U V D := by
  intro η H a a' b b'
  let _ : Nonempty (I → Y) := ⟨η⟩
  let W := blockPartition (fun z => w (S.piecewise z η)) T
  have hh : BlockCross W Finset.univ U V D :=
    blockCross_of_exchange (Finset.subset_univ _) hd (h η)
  have hi := hh η a a' b b'
  simp only [Finset.piecewise_univ, W, blockMass_partition hU hV] at hi
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card (I → Y) : ℝ)^2)
  dsimp [H]
  convert hi using 1 <;> ring

end TFIMCKG
