module

public import TFIMCKG.NewResults.Flags.Association
public import TFIMCKG.OrderedFKConditionalBatch

/-!
# Independent attempts in one round of reserve flags

Appendix J.3.3, L5017. Each attempt requires every flag from a
finite set of at most d rods. Independence is used for disjoint
sets of rods only. The argument permits repeated rods within a trial.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R I : Type} [Fintype R]

theorem bernoulliProductMass_bondFloor (p : R → ℝ) (e : R) :
    BondFloor (bernoulliProductMass p) e (p e) := by
  intro A ha
  let flip (ω : R → Bool) := Function.update ω e (!ω e)
  have hi : Function.Involutive flip := by
    intro ω
    funext r
    by_cases hr : r = e
    · subst r
      simp [flip]
    simp [flip,Function.update_of_ne hr]
  have h : p e * orderedMeasuredEventMass (bernoulliProductMass p) (fun ω => A ω ∧ ¬ω e = true) =
      (1-p e) * orderedMeasuredEventMass (bernoulliProductMass p) (fun ω => A ω ∧ ω e = true) := by
    rw [orderedMeasuredEventMass,orderedMeasuredEventMass,mul_sum,mul_sum]
    refine Fintype.sum_equiv (hi.toPerm flip) _ _ fun ω => ?_
    rw [show hi.toPerm flip ω = flip ω from rfl]
    have he : flip ω e = !ω e := Function.update_self _ _ _
    rw [show A (flip ω) ↔ A ω from ha ω _,he,Bool.not_eq_true',Bool.not_eq_true]
    by_cases hw : A ω ∧ ω e = false
    · rw [ite_eq_left hw,ite_eq_left hw]
      unfold bernoulliProductMass
      rw [← mul_prod_erase _ _ (mem_univ e),
        ← mul_prod_erase univ (fun i => bernoulliBitMass (p i) (flip ω i)) (mem_univ e)]
      rw [he,hw.2]
      simp only [bernoulliBitMass,Bool.not_false,↓reduceIte,Bool.false_eq_true]
      rw [← mul_assoc,← mul_assoc,mul_comm (p e)]
      refine congrArg (_ * ·) (prod_congr rfl fun i hi' => ?_)
      rw [show flip ω i = ω i from Function.update_of_ne (mem_erase.mp hi').1 _ _]
    simp [hw]
  rw [orderedMeasuredEventMass_split _ A (fun ω => ω e = true)]
  exact le_of_eq (by linarith only [h])

def noFlagTrial (s : Finset I) (A : I → Finset R) (ω : R → Bool) :=
  ∀ i ∈ s, ¬ orderedFKAllValue (A i) true ω

omit [Fintype R] in
theorem noFlagTrial_off {s : Finset I} {A : I → Finset R} {r : R}
    (hr : ∀ i ∈ s, r ∉ A i) : orderedFKDoesNotRead (noFlagTrial s A) r := by
  intro ω b
  refine forall_congr' fun i => forall_congr' fun hi => not_congr ?_
  exact orderedFKDoesNotRead_allValue _ _ _ (hr i hi) ω b

variable {p : ℝ} {s : Finset I} {A : I → Finset R} {d : ℕ}

theorem noFlagTrial_mass (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i ∈ s, (A i).card ≤ d) (hd : (s : Set I).PairwiseDisjoint A) :
    orderedMeasuredEventMass (bernoulliProductMass fun _ => p) (noFlagTrial s A) ≤
      (1-p^d)^s.card := by
  let μ : (R → Bool) → ℝ := bernoulliProductMass fun _ => p
  have hm : ∀ ω, 0 ≤ μ ω := bernoulliProductMass_nonneg _ (fun _ => hp)
  induction s using Finset.induction_on with
  | empty => simp [orderedMeasuredEventMass,noFlagTrial,bernoulliProduct_totalMass]
  | @insert i s hi ih =>
    have hr (r) (h : r ∈ A i) : orderedFKDoesNotRead (noFlagTrial s A) r := by
      refine noFlagTrial_off fun j hj => ?_
      exact disjoint_left.mp (hd (mem_insert_self _ _) (mem_insert_of_mem hj)
        (show i ≠ j from fun h => hi (h.symm ▸ hj))) h
    have h₁ := BondFloor.batch (μ := μ) hp.1 (A i)
      (fun e _ => bernoulliProductMass_bondFloor _ e) _ hr
    have h₂ := orderedMeasuredEventMass_split μ (noFlagTrial s A) (orderedFKAllValue (A i) true)
    have he : noFlagTrial (insert i s) A = fun ω => noFlagTrial s A ω ∧ ¬ orderedFKAllValue (A i) true ω := by
      funext ω
      simp only [noFlagTrial,forall_mem_insert,and_comm]
    have h₃ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hp.1 hp.2 (hs i (mem_insert_self _ _)))
      (orderedMeasuredEventMass_nonneg μ hm (noFlagTrial s A))
    rw [card_insert_of_notMem hi,pow_succ',he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (ih (fun j h => hs j (mem_insert_of_mem h)) (fun _ hu _ hv => hd (mem_insert_of_mem hu) (mem_insert_of_mem hv)))
      (sub_nonneg.mpr (pow_le_one₀ hp.1 hp.2)))
    change orderedMeasuredEventMass μ _ ≤ _
    change _ ≤ orderedMeasuredEventMass μ (fun ω => noFlagTrial s A ω ∧ orderedFKAllValue (A i) true ω) at h₁
    linarith only [h₁,h₂,h₃]

end TFIMCKG
