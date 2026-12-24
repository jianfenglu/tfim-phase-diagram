module

public import TFIMCKG.NewResults.Tile.Sector

/-!
# Bounding the mass where all four tiles miss

Appendix J.6.3 and J.8.1, L5202–5211 and L5287–5289. This estimate
uses the internal graph alone on each tile and the actual law of
the four joints. The bound is on parity mass before FK augmentation.
-/

@[expose] public noncomputable section
namespace TFIMCKG
namespace FourTiles
open Finset
open scoped Classical

variable {V E I : Type}

def inside (Q : FourEdges E I → Bool) (i : Fin 4) (e : E) := Q (.inl (i,e))

def passage (s d : E → V) (p q : I → V) (i : Fin 4) (Q : FourEdges E I → Bool) :=
  PortConnection s d (Set.range p) (Set.range q) (inside Q i)

variable [Fintype E] [Fintype I] (s d : E → V) (p q : I → V) (J : E → ℝ) (c : I → ℝ)

theorem joint_mass_product (X : Fin 4 → I → Bool) (F : Fin 4 → (E → Bool) → Prop) :
    orderedMeasuredEventMass
      (fun P : Fin 4 → E → Bool =>
        cycleMass (src s q) (dst d p) (coupling J c) (join (X,P)))
      (fun P => ∀ i, F i (P i)) =
    jointWeight c X * ∏ i, orderedMeasuredEventMass
      (sourceParityMass s d J (jointSource p q X i)) (F i) := by
  simp only [orderedMeasuredEventMass]
  rw [Fintype.prod_sum (fun i P => if F i P then
    sourceParityMass s d J (jointSource p q X i) P else 0),mul_sum]
  refine sum_congr rfl fun P _ => ?_
  by_cases h : ∀ i, F i (P i)
  · rw [ite_eq_left h,cycleMass_join]
    exact congrArg _ (prod_congr rfl fun i _ => (ite_eq_left (h i)).symm)
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  rw [prod_eq_zero (mem_univ i) (ite_eq_right hi),mul_zero]

theorem mass_product (F : Fin 4 → (E → Bool) → Prop) :
    orderedMeasuredEventMass (cycleMass (src s q) (dst d p) (coupling J c))
      (fun Q => ∀ i, F i (inside Q i)) =
    ∑ X, jointWeight c X * ∏ i, orderedMeasuredEventMass
      (sourceParityMass s d J (jointSource p q X i)) (F i) := by
  conv_lhs => rw [orderedMeasuredEventMass,← join.sum_comp,Fintype.sum_prod_type]
  exact sum_congr rfl fun X _ => joint_mass_product s d p q J c X F

variable [Fintype V] {J c}

theorem no_passage_le_separated (hJ : 0 ≤ J) (hc : 0 ≤ c) :
    orderedMeasuredEventMass (cycleMass (src s q) (dst d p) (coupling J c))
      (fun Q => ∀ i, ¬ passage s d p q i Q) ≤ separated s d p q J c := by
  have he := mass_product s d p q J c
    (fun _ P => ¬ PortConnection s d (Set.range p) (Set.range q) P)
  refine le_of_eq_of_le he (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
    (prod_le_prod₀ ?_ ?_) (jointWeight_nonneg _ hc))
  · exact fun _ _ => orderedMeasuredEventMass_nonneg _ (sourceParityMass_nonneg s d hJ _) _
  intro i _
  refine (le_div_iff₀' (neutral_pos s d)).mpr ?_
  exact sourceParityMass_no_portConnection_le s d hJ
    (binaryFiberSum_mem_range p (binaryBit ∘ X ((finRotate 4).symm i)))
    (binaryFiberSum_mem_range q (binaryBit ∘ X i))

theorem oddWeight_le_passage (hJ : 0 ≤ J) (hc : 0 ≤ c) (j i : Fin 4) :
    oddWeight s d p q J c j ≤
      orderedMeasuredEventMass (cycleMass (src s q) (dst d p) (coupling J c))
        (passage s d p q i) := by
  unfold oddWeight orderedMeasuredEventMass
  refine sum_le_sum fun Q _ => ?_
  obtain ⟨⟨X,P⟩,rfl⟩ := join.surjective Q
  simp only [seamCharge_join]
  by_cases he : binaryIncidence (src s q) (dst d p) (binaryBit ∘ join (X,P)) = 0
  · split
    next h => rw [ite_eq_left (show passage s d p q i (join (X,P)) from
      joint_odd_connection s d p q he h i)]
    exact ite_nonneg (cycleMass_nonneg _ _ _ (coupling_nonneg hJ hc) _) le_rfl
  simp [cycleMass,he]

end FourTiles

end TFIMCKG
