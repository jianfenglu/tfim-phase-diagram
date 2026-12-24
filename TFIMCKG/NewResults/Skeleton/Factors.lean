module

public import TFIMCKG.NewResults.Skeleton.Complement

/-!
# Factoring the parity law at a fixed family of shapes

Appendix J.2.1, p. 119, L4866–4879. For fixed inclusion, the parity
mass factors into one weight per selected component and the parity law on
the induced complement. The test function can observe every remaining
charged shape. The argument uses neither a coupling sign nor division.
-/

public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

private theorem cycleMass_afterRoot_of_outside {x : V} {P T : E → Bool}
    (hout : ∀ e, T e = true →
      oddPart s d P (s e) ≠ oddPart s d P x ∧ oddPart s d P (d e) ≠ oddPart s d P x) :
    cycleMass s d (afterRoot s d J x P) T = cycleMass s d J T := by
  rw [cycleMass_eq, cycleMass_eq]
  split
  · refine Finset.prod_congr rfl fun e _ => ?_
    cases he : T e
    · rfl
    · simp only [afterRoot, simonInsideWeight, Set.mem_ofPred_eq, ite_eq_left (hout e he), ↓reduceIte]
  · rfl

theorem cycleMass_shapeUnion_empty : cycleMass s d J (shapeUnion ∅) = 1 := by
  have h : binaryBit ∘ shapeUnion (∅ : Finset (E → Bool)) = 0 := by
    funext e
    simp
  rw [cycleMass_eq, h, map_zero]
  simp

variable [Fintype V] (p : E → Bool) (F : Finset (E → Bool))

private theorem cycleMass_shapeUnion_insert {R P : E → Bool}
    (hP : P ∈ chargedShapes s d R p) (hn : P ∉ F) (hF : F ⊆ chargedShapes s d R p) :
    cycleMass s d J (shapeUnion (insert P F)) =
      cycleMass s d J P * cycleMass s d J (shapeUnion F) := by
  obtain ⟨a, ha⟩ := exists_edge_of_seamCharge_ne_zero ((mem_chargedShapes s d R p).mp hP).1
  have hout := shapeUnion_outside s d R p F hP ha hn hF
  have hx := rootEdges_xor s d (s a) (rootEdges_self_of_mem_chargedShapes s d R p hP ha) hout
  have h := cycleMass_rootEdges s d J (s a) (exteriorSpinXor P (shapeUnion F))
  dsimp only at h
  rw [hx, exteriorSpinXor_involutive, cycleMass_afterRoot_of_outside s d J hout] at h
  rw [shapeUnion_insert s d R p F hP hn hF, h]

/-- The weight of compatible selected shapes factors over the individual masks. -/
theorem cycleMass_shapeUnion {R : E → Bool} (hF : F ⊆ chargedShapes s d R p) :
    cycleMass s d J (shapeUnion F) = ∏ P ∈ F, cycleMass s d J P := by
  induction F using Finset.induction_on with
  | empty => rw [cycleMass_shapeUnion_empty, Finset.prod_empty]
  | @insert P F hn ih =>
    obtain ⟨hP, hF⟩ := Finset.insert_subset_iff.mp hF
    rw [cycleMass_shapeUnion_insert s d J p F hP hn hF, ih hF, Finset.prod_insert hn]

variable (f : Finset (E → Bool) → ℝ)

private theorem sum_cycleMass_remove {R P : E → Bool} (hP : P ∈ chargedShapes s d R p)
    {a : E} (ha : P a = true) :
    (∑ Q, if P ∈ chargedShapes s d Q p then
      cycleMass s d J Q * f ((chargedShapes s d Q p).erase P) else 0) =
      cycleMass s d J P * ∑ T, cycleMass s d (afterRoot s d J (s a) P) T *
        f (chargedShapes s d T p) := by
  have hi := exteriorSpinXor_involutive P
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (hi.toPerm _) _ _ fun Q => ?_
  rw [show (hi.toPerm _) Q = exteriorSpinXor P Q from rfl]
  split
  next h =>
    have hm := cycleMass_rootEdges s d J (s a) Q
    dsimp only at hm
    rw [rootEdges_of_mem_chargedShapes s d Q p h ha] at hm
    rw [chargedShapes_xor s d Q p h, hm, mul_assoc]
  next h =>
    have hz : cycleMass s d (afterRoot s d J (s a) P) (exteriorSpinXor P Q) = 0 := by
      by_contra hne
      have hx := rootEdges_xor_of_cycleMass_ne_zero s d J (s a) P
        (rootEdges_self_of_mem_chargedShapes s d R p hP ha) hne
      rw [hi Q] at hx
      exact h ((mem_chargedShapes s d Q p).mpr ⟨((mem_chargedShapes s d R p).mp hP).1, s a, hx⟩)
    rw [hz, zero_mul, mul_zero]

/-- The full residual shape observable at a fixed inclusion has the parity
law with all bonds incident to the selected vertices set to zero. -/
theorem sum_cycleMass_chargedShapes {R : E → Bool} (hF : F ⊆ chargedShapes s d R p) :
    (∑ Q, if F ⊆ chargedShapes s d Q p then
      cycleMass s d J Q * f (chargedShapes s d Q p \ F) else 0) =
      cycleMass s d J (shapeUnion F) *
        ∑ T, cycleMass s d (simonInsideWeight s d (shapeFree s d F) J) T *
          f (chargedShapes s d T p) := by
  induction F using Finset.induction_on generalizing J with
  | empty =>
    rw [cycleMass_shapeUnion_empty, simonInsideWeight_shapeFree_empty]
    simp
  | @insert P F hn ih =>
    obtain ⟨hP, hF⟩ := Finset.insert_subset_iff.mp hF
    obtain ⟨a, ha⟩ := exists_edge_of_seamCharge_ne_zero ((mem_chargedShapes s d R p).mp hP).1
    have h := sum_cycleMass_remove s d J p (fun A => if F ⊆ A then f (A \ F) else 0) hP ha
    simp only [mul_ite, mul_zero] at h
    rw [ih _ hF, cycleMass_afterRoot_of_outside s d J (shapeUnion_outside s d R p F hP ha hn hF),
      simonInsideWeight_shapeFree_insert s d J F ha
        (rootEdges_self_of_mem_chargedShapes s d R p hP ha)] at h
    rw [cycleMass_shapeUnion_insert s d J p F hP hn hF, mul_assoc]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp only [Finset.insert_subset_iff, Finset.subset_erase, hn, not_false_eq_true, and_true,
      Finset.sdiff_insert, Finset.erase_sdiff_comm, ite_and]

/-- Product form of the inclusion identity before normalization. -/
theorem sum_cycleMass_chargedShapes_prod {R : E → Bool} (hF : F ⊆ chargedShapes s d R p) :
    (∑ Q, if F ⊆ chargedShapes s d Q p then
      cycleMass s d J Q * f (chargedShapes s d Q p \ F) else 0) =
      (∏ P ∈ F, cycleMass s d J P) *
        ∑ T, cycleMass s d (simonInsideWeight s d (shapeFree s d F) J) T *
          f (chargedShapes s d T p) := by
  rw [sum_cycleMass_chargedShapes s d J p F f hF, cycleMass_shapeUnion s d J p F hF]

end TFIMCKG
