module

public import TFIMCKG.NewResults.Flags.Packed

/-!
# Disjoint contact pairs for the two-target estimate

Appendix J.7.5, p. 134, L5271–5273. Fix the base graph before
sampling the flags. A pair of contacts can lie on a single rod.
Distinct trials use disjoint sets of rods.
-/

public section
namespace TFIMCKG
open Finset
open scoped Classical

/-- Greedily select exactly `m` pairs. At each stage the union of the
previously selected rods has size at most twice the number of pairs. -/
theorem exists_disjoint_rod_pairs {R : Type} (P : R → R → Prop) (m : ℕ)
    (h : ∀ D : Finset R, D.card < 2*m → ∃ x y, P x y ∧ x ∉ D ∧ y ∉ D) :
    ∃ M : Finset (R × R), M.card = m ∧ (∀ e ∈ M, P e.1 e.2) ∧
      (M : Set (R × R)).PairwiseDisjoint (fun e => ({e.1, e.2} : Finset R)) := by
  induction m with
  | zero => exact ⟨∅, card_empty, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨M, hM, hP, hd⟩ := ih (fun D hD => h D (by omega))
    let ends (e : R × R) := ({e.1, e.2} : Finset R)
    have hsize := card_biUnion_le_card_mul M ends 2 (fun _ _ => card_le_two)
    obtain ⟨x, y, hxy, hx, hy⟩ := h (M.biUnion ends) (by omega)
    have hn : (x, y) ∉ M := fun he => hx (mem_biUnion.mpr ⟨_, he, mem_insert_self _ _⟩)
    refine ⟨insert (x, y) M, by rw [card_insert_of_notMem hn, hM], ?_, ?_⟩
    · rw [forall_mem_insert]
      exact ⟨hxy, hP⟩
    rw [coe_insert]
    refine hd.insert_of_notMem hn (fun e he => disjoint_left.mpr ?_)
    intro z hz hze
    have hzM : z ∈ M.biUnion ends := mem_biUnion.mpr ⟨e, he, hze⟩
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx hzM
    exact hy hzM

/-- Given a fixed eligible relation, the chance that no pair has all
its rods flagged is bounded by the failure of `m` independent trials. -/
theorem flagMass_noPair {R : Type} [Fintype R] {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (P : R → R → Prop) (m : ℕ)
    (h : ∀ D : Finset R, D.card < 2*m → ∃ x y, P x y ∧ x ∉ D ∧ y ∉ D) :
    flagMass p (fun φ => ¬∃ x y, P x y ∧ φ x = true ∧ φ y = true) ≤ (1-p^2)^m := by
  obtain ⟨M, hM, hP, hd⟩ := exists_disjoint_rod_pairs P m h
  have hb := noFlagTrial_mass (d := 2) hp (fun _ _ => card_le_two) hd
  rw [hM] at hb
  refine le_trans (flagMass_mono hp ?_) hb
  intro φ hn e he ha
  exact hn ⟨e.1, e.2, hP e he, ha _ (mem_insert_self _ _), ha _ (by simp)⟩

end TFIMCKG
