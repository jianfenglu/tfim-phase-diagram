module

public import TFIMCKG.NewResults.Groups.Connect

/-!
# Relabeling listed vertices

Appendix J.3.3, p. 124, L5012–5015. A bijection on the listed vertices
moves the retained subset and the tests for even parity. The rod flags
stay fixed throughout this change of variables.
-/

public section
namespace TFIMCKG
open Finset

variable {R V W : Type} (e : V ≃ W) {visit : V → R → Prop} {visit' : W → R → Prop}

/-- Every parity test corresponds to a parity test on the relabeled vertices. -/
theorem flagsEven_map_equiv (he : ∀ v r, visit v r ↔ visit' (e v) r)
    (T : Finset V) (ω : R → Bool) :
    FlagsEven visit T ω ↔ FlagsEven visit' (T.map e.toEmbedding) ω := by
  unfold FlagsEven
  refine (e.arrowCongr (Equiv.refl Bool)).forall_congr fun c => ?_
  simp only [RodLabels, forall_mem_map, sum_map, Equiv.toEmbedding_apply,
    Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_apply, he]

/-- Relabeling the vertices does not change the average over fair subsets and rod flags. -/
theorem fairFlagSuccess_equiv [Fintype V] [Fintype W] [Fintype R]
    (he : ∀ v r, visit v r ↔ visit' (e v) r) (p : ℝ) :
    fairFlagSuccess visit p = fairFlagSuccess visit' p := by
  unfold fairFlagSuccess fairSubsets
  rw [card_univ, card_univ, Fintype.card_congr e]
  refine congrArg (· / (2 : ℝ) ^ Fintype.card W) ?_
  refine Finset.sum_equiv e.finsetCongr ?_ fun T _ => ?_
  · intro T
    rw [mem_powerset, mem_powerset]
    exact iff_of_true (subset_univ _) (subset_univ _)
  · exact congrArg (flagMass p) (funext fun ω => propext (flagsEven_map_equiv e he T ω))

end TFIMCKG
