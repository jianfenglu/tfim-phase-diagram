module

public import TFIMCKG.OrderedFKMeshMoments
public import TFIMCKG.OrderedFKConditionalBatch
public import TFIMCKG.OrderedFiniteContourCost

/-!
# Joint moments determine a finite flag law

For Appendix J.3.3, p. 124, L5015. It suffices to know the probabilities
of prescribing the same bit on arbitrary sets of sites. Use the open bit
for complete rods and the closed bit for unions of rounds.
-/

public section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R Ω : Type} [Fintype Ω] [DecidableEq R]

/-- A prescription of the opposite bit removes exactly one subevent. -/
private theorem flag_mass_insert (w : Ω → ℝ) (X : Ω → R → Bool) (b : Bool)
    (S T : Finset R) (i : R) :
    orderedMeasuredEventMass w (fun ω =>
      orderedFKAllValue S b (X ω) ∧ orderedFKAllValue (insert i T) (!b) (X ω)) =
    orderedMeasuredEventMass w (fun ω =>
      orderedFKAllValue S b (X ω) ∧ orderedFKAllValue T (!b) (X ω)) -
    orderedMeasuredEventMass w (fun ω =>
      orderedFKAllValue (insert i S) b (X ω) ∧ orderedFKAllValue T (!b) (X ω)) := by
  unfold orderedMeasuredEventMass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : X ω i = b <;> simp [orderedFKAllValue, h, Bool.eq_not_iff]

variable [Fintype R]

theorem bernoulliProductMass_allValue (p : R → ℝ) (b : Bool) (S : Finset R) :
    orderedMeasuredEventMass (bernoulliProductMass p) (orderedFKAllValue S b) =
      ∏ i ∈ S, bernoulliBitMass (p i) b := by
  let f (i : R) (a : Bool) := if i ∈ S → a = b then bernoulliBitMass (p i) a else 0
  calc
    _ = ∑ a : R → Bool, ∏ i, f i (a i) := by
      refine sum_congr rfl fun a _ => ?_
      simp only [f, Fintype.prod_ite_zero, bernoulliProductMass, orderedFKAllValue]
      congr
    _ = ∏ i, ∑ a, f i a := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [← Fintype.prod_ite_mem S (fun i => bernoulliBitMass (p i) b)]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> cases b <;> simp [f, hi, bernoulliBitMass]

/-- Recover the mass of each configuration by imposing the remaining bits
one at a time. The empty-set moment already includes normalization. -/
theorem flag_mass_eq_bernoulliProductMass (w : Ω → ℝ) (X : Ω → R → Bool)
    (p : R → ℝ) (b : Bool) (h : ∀ S : Finset R,
      orderedMeasuredEventMass w (fun ω => orderedFKAllValue S b (X ω)) =
        ∏ i ∈ S, bernoulliBitMass (p i) b) (z : R → Bool) :
    orderedMeasuredEventMass w (fun ω => X ω = z) = bernoulliProductMass p z := by
  have hST (S T : Finset R) :
      orderedMeasuredEventMass w (fun ω =>
        orderedFKAllValue S b (X ω) ∧ orderedFKAllValue T (!b) (X ω)) =
      orderedMeasuredEventMass (bernoulliProductMass p) (fun a =>
        orderedFKAllValue S b a ∧ orderedFKAllValue T (!b) a) := by
    induction T using Finset.induction_on generalizing S with
    | empty =>
      simpa [orderedFKAllValue] using! (h S).trans (bernoulliProductMass_allValue p b S).symm
    | insert i T _ ih =>
      rw [flag_mass_insert w X b S T i, ih, ih]
      exact (flag_mass_insert (bernoulliProductMass p) id b S T i).symm
  let S := univ.filter fun i => z i = b
  let T := univ.filter fun i => z i ≠ b
  have hz (a : R → Bool) :
      (orderedFKAllValue S b a ∧ orderedFKAllValue T (!b) a) ↔ a = z := by
    constructor
    · intro ha
      funext i
      by_cases hi : z i = b
      · exact (ha.1 i (mem_filter.mpr ⟨mem_univ _, hi⟩)).trans hi.symm
      · exact (ha.2 i (mem_filter.mpr ⟨mem_univ _, hi⟩)).trans (Bool.eq_not_of_ne hi).symm
    · rintro rfl
      exact ⟨fun _ hi => (mem_filter.mp hi).2,
        fun _ hi => Bool.eq_not_of_ne (mem_filter.mp hi).2⟩
  have he := hST S T
  simp only [hz] at he
  refine he.trans ?_
  unfold orderedMeasuredEventMass
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · exact ite_eq_left rfl
  · exact fun _ _ ha => ite_eq_right ha

/-- Arbitrary test functions can be evaluated under the product law. -/
theorem sum_flag_eq_bernoulliProductMass (w : Ω → ℝ) (X : Ω → R → Bool)
    (p : R → ℝ) (b : Bool) (h : ∀ S : Finset R,
      orderedMeasuredEventMass w (fun ω => orderedFKAllValue S b (X ω)) =
        ∏ i ∈ S, bernoulliBitMass (p i) b) (F : (R → Bool) → ℝ) :
    (∑ ω, w ω * F (X ω)) = ∑ z, bernoulliProductMass p z * F z := by
  simp_rw [← flag_mass_eq_bernoulliProductMass w X p b h, orderedMeasuredEventMass,
    sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  exact (Fintype.sum_ite_eq (X ω) (fun z => w ω * F z)).symm

end TFIMCKG
