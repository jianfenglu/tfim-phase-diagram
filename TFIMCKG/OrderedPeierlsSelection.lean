module
public import TFIMCKG.OrderedBandWitness
public import Mathlib.MeasureTheory.Measure.Real

/-! Greedy collar-disjoint extraction for Peierls contours. No spatial
independence is used: the multiplier is the actual count of conflicts. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators
variable {E : Type*}

/-- From arbitrary distinct edges of a dual contour extract a
pairwise collar-disjoint family losing at most the bounded number of
collars excluded by one chosen edge. -/
theorem orderedGreedy_conflict_free (N : E → Finset E) (H : ℕ)
    (hself : ∀ e, e ∈ N e) (hsym : ∀ e f, e ∈ N f ↔ f ∈ N e)
    (hN : ∀ e, (N e).card ≤ H) (S : Finset E) :
    ∃ T ⊆ S, (∀ e ∈ T, ∀ f ∈ T, e ≠ f → f ∉ N e) ∧ S.card ≤ H*T.card := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases hS : S = ∅
  · subst S
    exact ⟨∅,Finset.Subset.rfl,by simp⟩
  · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let R := S \ N x
    have hRsub : R ⊂ S := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.sdiff_subset,?_⟩
      intro h
      have hu : x ∈ R := by rw [h]; exact hx
      exact (Finset.mem_sdiff.mp hu).2 (hself x)
    obtain ⟨T,hT,hsep,hcard⟩ := ih R hRsub
    have hxt : x ∉ T := fun hx' => (Finset.mem_sdiff.mp (hT hx')).2 (hself x)
    refine ⟨insert x T, Finset.insert_subset hx (hT.trans Finset.sdiff_subset), ?_, ?_⟩
    · intro e he f hf hne
      rcases Finset.mem_insert.mp he with heq|heT
      · subst e
        rcases Finset.mem_insert.mp hf with hfq|hfT
        · subst f
          exact False.elim (hne rfl)
        · exact (Finset.mem_sdiff.mp (hT hfT)).2
      · rcases Finset.mem_insert.mp hf with hfq|hfT
        · subst f
          intro hc
          exact (Finset.mem_sdiff.mp (hT heT)).2 ((hsym x e).mp hc)
        · exact hsep e heT f hfT hne
    · have hd : R.card + (S ∩ N x).card = S.card := Finset.card_sdiff_add_card_inter S (N x)
      have hb : (S ∩ N x).card ≤ H :=
        (Finset.card_le_card Finset.inter_subset_right).trans (hN x)
      rw [Finset.card_insert_of_notMem hxt,Nat.mul_succ,← hd]
      exact Nat.add_le_add hcard hb

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The paper's separated-edge all-closed bound implies a Peierls
bound for a whole contour. Setting epsilon=q^H avoids fractional
exponents, with no ceiling or floor loss. -/
theorem orderedContour_all_closed_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (Closed : E → Set Ω) (N : E → Finset E) (H : ℕ)
    (hself : ∀ e, e ∈ N e) (hsym : ∀ e f, e ∈ N f ↔ f ∈ N e)
    (hN : ∀ e, (N e).card ≤ H) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hsep : ∀ T : Finset E, (∀ e ∈ T, ∀ f ∈ T, e ≠ f → f ∉ N e) →
      μ.real {w | ∀ e ∈ T, w ∈ Closed e} ≤ (q^H)^T.card)
    (S : Finset E) :
    μ.real {w | ∀ e ∈ S, w ∈ Closed e} ≤ q^S.card := by
  obtain ⟨T,hTS,hT,hcard⟩ := orderedGreedy_conflict_free N H hself hsym hN S
  calc
    _ ≤ μ.real {w | ∀ e ∈ T, w ∈ Closed e} := by
      exact measureReal_mono (fun w hw e he => hw e (hTS he)) (measure_ne_top _ _)
    _ ≤ (q^H)^T.card := hsep T hT
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hq₀ hq₁ hcard

end TFIMCKG
