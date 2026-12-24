module

public import TFIMCKG.NewResults.Tile.Rotate
import TFIMCKG.OrderedFiniteContourPeierls

/-!
# A lower bound on the original parity passage in any chosen tile

Appendix J.6.3, L5200–5211. If the elbow weight is at most twice the
straight weight, compare the odd sectors. Otherwise the separated
comparator bounds simultaneous failure by half the elbow weight.
-/

@[expose] public noncomputable section
namespace TFIMCKG
namespace FourTiles
open Finset
open scoped Classical

variable {V E I : Type} [Fintype E] [Fintype I] [Fintype V]
  (s d : E → V) (p q : I → V) {J : E → ℝ} {c : I → ℝ}

theorem sum_passage_bound (hJ : 0 ≤ J) (hc : 0 ≤ c) (i : Fin 4) :
    total s d p q J c ≤ separated s d p q J c +
      4 * orderedMeasuredEventMass (cycleMass (src s q) (dst d p) (coupling J c))
        (passage s d p q i) := by
  let w := cycleMass (src s q) (dst d p) (coupling J c)
  let f := passage s d p q
  have he : total s d p q J c = orderedMeasuredEventMass w (fun Q => ∀ j, ¬ f j Q) +
      orderedMeasuredEventMass w (fun Q => ∃ j ∈ univ, f j Q) := by
    unfold total orderedMeasuredEventMass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun Q _ => ?_
    by_cases h : ∀ j, ¬ f j Q
    · simp [h,w]
    rw [ite_eq_right h,ite_eq_left (by simpa using not_forall_not.mp h),zero_add]
  rw [he]
  refine add_le_add (no_passage_le_separated s d p q hJ hc)
    ((orderedMeasuredEventMass_finset_union_le w (cycleMass_nonneg _ _ _
      (coupling_nonneg hJ hc)) univ f).trans_eq ?_)
  have heq (j : Fin 4) :
      orderedMeasuredEventMass w (f j) = orderedMeasuredEventMass w (f i) :=
    mass_inside_eq s d p q J c (PortConnection s d (Set.range p) (Set.range q)) j i
  rw [sum_congr rfl (fun j _ => heq j),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [w,f]

theorem passage_probability_ge (hJ : 0 ≤ J) (hc : 0 ≤ c) {η : ℝ} (hη : 0 ≤ η)
    (q' : I → V) (j : Fin 4)
    (hs : separated s d p q J c ≤ total s d p q' J c)
    (ho : η * total s d p q' J c ≤ oddWeight s d p q J c j) (i : Fin 4) :
    min (η/2) (1/8) ≤
      orderedMeasuredEventMass (cycleMass (src s q) (dst d p) (coupling J c))
        (passage s d p q i) / total s d p q J c := by
  have ht : 0 < total s d p q J c := total_pos s d p q
  rw [le_div_iff₀ ht]
  by_cases h : total s d p q J c ≤ 2 * total s d p q' J c
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le).trans
      (le_trans ?_ (ho.trans (oddWeight_le_passage s d p q hJ hc j i)))
    linarith only [mul_le_mul_of_nonneg_left h hη]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le).trans ?_
  linarith only [sum_passage_bound s d p q hJ hc i,hs,not_le.mp h]

end FourTiles
end TFIMCKG
