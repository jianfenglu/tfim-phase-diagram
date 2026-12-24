module

public import TFIMCKG.NewResults.Contacts.Family

/-!
# Selecting one contact rod from two named shapes

Appendix J.3.1, L4970. An arbitrary deterministic rule sees the
two colored shapes and the shift. It has no access to other shapes,
to thinning, or to reserve edges. We allow both orders of the pair.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {w h M : ℕ}

abbrev PairRodRule (w h M : ℕ) :=
  Bool × Fin w → NamedShape w h M → NamedShape w h M → CylinderVertex w h

def namedAt [NeZero w] (z : Bool × Fin w) :
    NamedShape w h M → CylinderShape w h M := Sum.elim id (shiftShape z h M)

def ChoosesContact [NeZero w] (f : PairRodRule w h M) : Prop :=
  ∀ z a b, traceContact (namedAt z a) (namedAt z b) →
    visitsRod (f z a b) (namedAt z a) ∧ visitsRod (f z a b) (namedAt z b)

theorem exists_pairRodRule [NeZero w] [NeZero h] :
    ∃ f : PairRodRule w h M, ChoosesContact f := by
  refine ⟨fun z a b => if e : traceContact (namedAt z a) (namedAt z b)
    then e.choose else (0,0),?_⟩
  intro z a b hc
  simpa only [dite_eq_left hc] using hc.choose_spec

variable (f : PairRodRule w h M) (z : Bool × Fin w) (t : SkeletonPair w h M)

def listedRod (v u : ListedVertex t) :=
  f z (listedName t v) (listedName t u)

def selectPairRods : Finset (CylinderVertex w h) :=
  let s := t.1.disjSum t.2
  if s.card ≤ 4 then (s ×ˢ s).image (fun e => f z e.1 e.2) else ∅

theorem selectPairRods_card : (selectPairRods f z t).card ≤ 16 := by
  unfold selectPairRods
  dsimp only
  split
  next he =>
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul he he
  simp

variable [NeZero w]

theorem namedAt_listedName (v : ListedVertex t) :
    namedAt z (listedName t v) = listedAt t z v := by
  cases v <;> rfl

theorem listedRod_visits (hf : ChoosesContact f) {v u : ListedVertex t}
    (hc : traceContact (listedAt t z v) (listedAt t z u)) :
    visitsRod (listedRod f z t v u) (listedAt t z v) ∧
    visitsRod (listedRod f z t v u) (listedAt t z u) := by
  simpa only [listedRod,namedAt_listedName] using
    hf z (listedName t v) (listedName t u) (by simpa only [namedAt_listedName] using hc)

theorem listedRod_load {Δ : ℝ} (he : ¬ shiftLoadException Δ (selectPairRods f) z t)
    (v u : ListedVertex t) :
    ((univ.filter fun a => visitsRod (listedRod f z t v u) (listedAt t z a)).card:ℝ) ≤ Δ := by
  rw [listed_visitors]
  let s : Finset (NamedShape w h M) := {listedName t v,listedName t u}
  have hs : s.card ≤ 4 := by
    dsimp only [s]
    exact (card_insert_le _ _).trans (by simp)
  have hm : s ⊆ t.1.disjSum t.2 :=
    insert_subset (listedName_mem t v) (singleton_subset_iff.mpr (listedName_mem t u))
  have ht : containsTuple s.toLeft s.toRight t :=
    ⟨fun _ h => inl_mem_disjSum.mp (hm (mem_toLeft.mp h)),
     fun _ h => inr_mem_disjSum.mp (hm (mem_toRight.mp h))⟩
  by_contra! hl
  refine he ⟨(s.toLeft,s.toRight),by simpa only [card_toLeft_add_card_toRight] using hs,
    ht,listedRod f z t v u,?_,hl⟩
  simp only [selectPairRods,toLeft_disjSum_toRight,ite_eq_left hs]
  exact mem_image.mpr ⟨(listedName t v,listedName t u),by simp [s],rfl⟩

end TFIMCKG
