module

public import TFIMCKG.NewResults.Groups.Connect
public import TFIMCKG.NewResults.Contacts.Family

/-!
# Fair thinning of a pair of skeletons

Appendix J.3.3, p. 124, L5012–5015. Label each mask by its copy before
thinning. The two independent choices of retained masks then give exactly
one subset of the listed vertices, including when both copies share a mask.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset

variable {V W R : Type}

/-- A test on embedded vertices restricts to the original vertices, and every test extends. -/
theorem flagsEven_map (e : V ↪ W) {visit : V → R → Prop} {visit' : W → R → Prop}
    (he : ∀ v r, visit v r ↔ visit' (e v) r) (T : Finset V) (ω : R → Bool) :
    FlagsEven visit T ω ↔ FlagsEven visit' (T.map e) ω := by
  unfold FlagsEven
  rw [(e.injective.surjective_comp_right (γ := Bool)).forall]
  simp only [RodLabels, forall_mem_map, sum_map, Function.comp_apply, he]

/-- Fair thinning commutes with injective relabeling. -/
theorem fairSubsets_map (e : V ↪ W) (s : Finset V) (f : Finset W → ℝ) :
    fairSubsets (fun T => f (T.map e)) s = fairSubsets f (s.map e) := by
  unfold fairSubsets
  rw [card_map]
  refine congrArg (· / (2 : ℝ) ^ s.card) ?_
  refine sum_bij (fun T _ => T.map e) ?_ (fun _ _ _ _ h => map_injective e h) ?_ (fun _ _ => rfl)
  · exact fun _ hT => mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hT))
  · intro U hU
    obtain ⟨T, hT, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hU)
    exact ⟨T, mem_powerset.mpr hT, rfl⟩

/-- A fair subset of the disjoint sum consists of two independent fair subsets. -/
theorem fairSubsets_disjSum (s : Finset V) (t : Finset W) (f : Finset (V ⊕ W) → ℝ) :
    fairSubsets f (s.disjSum t) =
      fairSubsets (fun A => fairSubsets (fun B => f (A.disjSum B)) t) s := by
  unfold fairSubsets
  rw [card_disjSum, pow_add, ← Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ t.card),
    ← sum_product']
  refine congrArg (· / ((2 : ℝ) ^ s.card * 2 ^ t.card)) ?_
  symm
  refine Finset.sum_equiv Finset.sumEquiv.symm.toEquiv ?_ (fun _ _ => rfl)
  intro u
  change _ ↔ u.1.disjSum u.2 ∈ (s.disjSum t).powerset
  simp only [mem_product, mem_powerset, disjSum_subset, toLeft_disjSum, toRight_disjSum]

variable {w h M : ℕ}

/-- Success probability for the two present lists, with only the rod flags still random. -/
def unshiftedFlagMass (p : ℝ) (t : SkeletonPair w h M) :=
  flagMass p (FlagsEven (fun (v : ListedVertex t) x => visitsRod x (listedShape t v)) univ)

private def listedEmbedding (t : SkeletonPair w h M) : ListedVertex t ↪ NamedShape w h M :=
  ⟨listedName t, Subtype.val_injective.sumMap Subtype.val_injective⟩

private theorem map_listedEmbedding_univ (t : SkeletonPair w h M) :
    univ.map (listedEmbedding t) = t.1.disjSum t.2 := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro u hu
    obtain ⟨v, _, rfl⟩ := mem_map.mp hu
    exact listedName_mem t v
  · rw [card_map, card_univ, listed_card, card_disjSum]

private def namedVisit (u : NamedShape w h M) (x : CylinderVertex w h) : Prop :=
  visitsRod x (Sum.elim id id u)

private theorem flagMass_listedShape (t : SkeletonPair w h M) (p : ℝ)
    (T : Finset (ListedVertex t)) :
    flagMass p (FlagsEven (fun v x => visitsRod x (listedShape t v)) T) =
      flagMass p (FlagsEven namedVisit (T.map (listedEmbedding t))) := by
  refine congrArg (flagMass p) (funext fun ω =>
    propext (flagsEven_map (listedEmbedding t) ?_ T ω))
  rintro (v | v) x <;> rfl

/-- Thinning the listed vertices is the independent thinning of the two skeletons. -/
theorem fairFlagSuccess_listedShape (t : SkeletonPair w h M) (p : ℝ) :
    fairFlagSuccess (fun (v : ListedVertex t) x => visitsRod x (listedShape t v)) p =
      fairSubsets (fun A => fairSubsets (fun B => unshiftedFlagMass p (A, B)) t.2) t.1 := by
  unfold fairFlagSuccess unshiftedFlagMass
  simp only [flagMass_listedShape, map_listedEmbedding_univ]
  rw [fairSubsets_map (listedEmbedding t) univ (fun T => flagMass p (FlagsEven namedVisit T)),
    map_listedEmbedding_univ, fairSubsets_disjSum]

end TFIMCKG
