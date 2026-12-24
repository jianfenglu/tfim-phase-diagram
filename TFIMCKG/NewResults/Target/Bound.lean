module

public import TFIMCKG.NewResults.Target.Visit
public import TFIMCKG.NewResults.Target.Explore
public import TFIMCKG.NewResults.Target.Pair
import TFIMCKG.NewResults.Currents.Energy

/-!
# The two-target error for an arbitrary fixed base

Appendix J.7.5, pp. 133–134, L5264–5273. Each direction of the search
costs at most (1-p)^m. The remaining term uses a matching chosen in
the base before the flags have been examined.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {R E : Type} [Fintype R] {M : ℕ} (s d : E → R)
  (X Y : Set (GraphFKVertex R M)) (U : GraphFKEdge R E M → Bool)
  {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (m : ℕ)

def twoTargetFailure (m : ℕ) (U : GraphFKEdge R E M → Bool) :=
  pairBudget s d X Y U (6*m) ∧ ¬ PortConnection (graphFKSrc s) (graphFKDst d) X Y U

include hp in
theorem flagMass_visits_le :
    flagMass p (fun φ => m ≤ (targetVisits s d X Y U φ).card ∧
      ¬ PortConnection (graphFKSrc s) (graphFKDst d) X Y (targetGraph X Y U φ)) ≤ (1-p)^m :=
  (flagMass_mono hp (fun _ h => ⟨h.1,targetVisits_off h.2⟩)).trans
    (flagMass_unseen hp (targetRods Y) (fun φ => targetVisits s d X Y U φ)
      (fun φ => targetVisits_subset s d X Y U φ) (fun φ => targetVisits_congr s d X Y U φ) m)

include hp in
theorem flagMass_twoTarget :
    flagMass p (fun φ => twoTargetFailure s d X Y m (targetGraph X Y U φ)) ≤
      2*(1-p)^m + (1-p^2)^m := by
  let F (φ : R → Bool) := twoTargetFailure s d X Y m (targetGraph X Y U φ)
  let A (φ : R → Bool) := m ≤ (targetVisits s d X Y U φ).card
  let B (φ : R → Bool) := m ≤ (targetVisits s d Y X U φ).card
  have h₁ : flagMass p (fun φ => F φ ∧ A φ) ≤ (1-p)^m :=
    (flagMass_mono hp fun _ h => ⟨h.2,h.1.2⟩).trans (flagMass_visits_le s d X Y U hp m)
  have h₂ : flagMass p (fun φ => (F φ ∧ ¬ A φ) ∧ B φ) ≤ (1-p)^m := by
    refine le_trans (flagMass_mono hp ?_) (flagMass_visits_le s d Y X U hp m)
    intro φ h
    refine ⟨h.2,fun hc => h.1.1.2 ?_⟩
    rw [targetGraph_comm]
    exact hc.flip
  let G (φ : R → Bool) := (F φ ∧ ¬ A φ) ∧ ¬ B φ
  have h₃ : flagMass p G ≤ (1-p^2)^m := by
    by_cases he : ∃ φ, G φ
    · obtain ⟨φ,⟨⟨hb,hf⟩,ha⟩,hc⟩ := he
      have h := hb.retain hf (lt_of_not_ge ha) (lt_of_not_ge hc)
      refine le_trans (flagMass_mono hp ?_) (flagMass_noPair hp (projectedPair s d X Y U) m
        (fun D hD => h D (by omega)))
      rintro ψ hψ ⟨a,b,hab,ha,hb⟩
      exact hψ.1.1.2 (hab.attach s d ha hb)
    have : flagMass p G = 0 := by
      push Not at he
      simp [flagMass,orderedMeasuredEventMass,he]
    rw [this]
    exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2)) _
  change flagMass p F ≤ _
  rw [flagMass,orderedMeasuredEventMass_split _ F A,
    orderedMeasuredEventMass_split _ (fun φ => F φ ∧ ¬ A φ) B]
  refine (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq ?_
  ring

end TFIMCKG
