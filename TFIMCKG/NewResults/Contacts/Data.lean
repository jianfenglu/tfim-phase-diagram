module

public import TFIMCKG.NewResults.Contacts.Rule

/-!
# The deterministic data needed for fair thinning

Appendix J.3.1 and J.3.3–5, L4966–4978 and L5017–5042. Only the
consequences of winding and the chosen-rod bound are needed to
estimate the probability of a successful thinning and promotion.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V R : Type} [Fintype V]

def shareRod (visit : V → R → Prop) (v u : V) : Prop :=
  ∃ r, visit v r ∧ visit u r

/-- Contacts within a copy can be used by a hub. The degree test uses
only the relation E between different copies. -/
structure ContactData (m : ℕ) (Δ : ℝ) (s : ℕ → ℝ)
    (visit : V → R → Prop) (rod : V → V → R) (E H : V → V → Prop) : Prop where
  size : m ≤ Fintype.card V ∧ Fintype.card V ≤ 4*m
  edge : ∀ v u, E v u → v ≠ u ∧ shareRod visit v u
  hub : ∀ v u, H v u → E v u ∧ ∀ a, shareRod visit v a ∨ shareRod visit u a
  chosen : ∀ v u, shareRod visit v u → visit v (rod v u) ∧ visit u (rod v u)
  load : ∀ v u, ((univ.filter fun a => visit a (rod v u)).card:ℝ) ≤ Δ
  alternative : contactAlternative m s E H

variable {w h M k m : ℕ} [NeZero w] (t : SkeletonPair w h M)
    (f : PairRodRule w h M) (z : Bool × Fin w) {B Δ ε K g : ℝ}

def listedData (m : ℕ) (Δ : ℝ) (s : ℕ → ℝ) : Prop :=
  ContactData m Δ s (fun v x => visitsRod x (listedAt t z v)) (listedRod f z t)
    (crossContact (listedColor t) (listedShape t) z) (crossHub (listedColor t) (listedShape t) z)

def inSizeBin (m : ℕ) (F : Finset (CylinderShape w h M)) :=
  m ≤ F.card ∧ F.card ≤ 2*m

def missesTooMany (ε : ℝ) (F : Finset (CylinderShape w h M)) :=
  ∃ P ∈ F, ε ≤ (missedCuts horizontalCut P:ℝ) / w

omit [NeZero w] in
theorem listed_color_sizes (hbin : inSizeBin m t.1 ∧ inSizeBin m t.2) (b : Bool) :
    m ≤ (univ.filter fun v => listedColor t v = b).card ∧
      (univ.filter fun v => listedColor t v = b).card ≤ 2*m := by
  rw [listed_color_card]
  cases b
  · exact hbin.1
  · exact hbin.2

omit [NeZero w] in
theorem listed_seams (hmiss : ¬ (missesTooMany ε t.1 ∨ missesTooMany ε t.2))
    (v : ListedVertex t) : (missedCuts horizontalCut (listedShape t v):ℝ) / w < ε := by
  cases v with
  | inl x => exact lt_of_not_ge fun h => hmiss (.inl ⟨_,x.property,h⟩)
  | inr x => exact lt_of_not_ge fun h => hmiss (.inr ⟨_,x.property,h⟩)

theorem listedData_of_alternative [NeZero h] (hf : ChoosesContact f)
    (hp : iidMass (transverseSkeleton K g M w h) t ≠ 0)
    (hbin : inSizeBin m t.1 ∧ inSizeBin m t.2)
    (he : ¬ shiftLoadException Δ (selectPairRods f) z t)
    {s : ℕ → ℝ} (ha : contactAlternative m s (crossContact (listedColor t) (listedShape t) z)
      (crossHub (listedColor t) (listedShape t) z)) :
    listedData t f z m Δ s := by
  refine ⟨color_card_bounds _ (listed_color_sizes t hbin),?_,?_,?_,listedRod_load f z t he,ha⟩
  · exact fun _ _ hc => ⟨fun e => hc.1 (congrArg _ e),hc.2⟩
  · exact fun _ _ hr => ⟨⟨hr.1,hr.2.1⟩,listed_hub_contact t z hp hr⟩
  exact fun _ _ => listedRod_visits f z t hf

end TFIMCKG
