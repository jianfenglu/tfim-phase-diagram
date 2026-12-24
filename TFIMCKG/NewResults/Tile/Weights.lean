module

public import TFIMCKG.NewResults.Tile.Ring

/-!
# Decomposing the four-tile parity law

Appendix J.6.2, L5188–5198. The weight at a joint configuration
factors into the joint-edge monomial and the four internal source
sums. The identities include all zero-weight configurations.
-/

@[expose] public noncomputable section
namespace TFIMCKG
namespace FourTiles
open Finset
open scoped Classical

variable {V E I : Type} [Fintype E] [Fintype I]
  (s d : E → V) (p q : I → V) (J : E → ℝ) (c : I → ℝ)
  (X : Fin 4 → I → Bool) (P : Fin 4 → E → Bool)

def jointWeight := ∏ i, simonWeight (Real.tanh ∘ c) (binaryBit ∘ X i)

def tileWeight (i : Fin 4) :=
  simonSourceSum s d (Real.tanh ∘ J) (jointSource p q X i)

def configurationWeight := jointWeight c X * ∏ i, tileWeight s d p q J X i

theorem cycleMass_join :
    cycleMass (src s q) (dst d p) (coupling J c) (join (X,P)) =
      jointWeight c X * ∏ i, sourceParityMass s d J (jointSource p q X i) (P i) := by
  rw [cycleMass,even_join_iff]
  by_cases h : ∀ i, binaryIncidence s d (binaryBit ∘ P i) = jointSource p q X i
  · simp only [sourceParityMass,h,forall_const,ite_true,jointWeight,simonWeight,Fintype.prod_sum_type,
      Fintype.prod_prod_type,Function.comp_apply,join,Equiv.coe_fn_mk,coupling]
    rw [mul_comm]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  rw [prod_eq_zero (mem_univ i) (by rw [sourceParityMass,ite_eq_right hi]),mul_zero]

theorem sum_cycleMass_join :
    (∑ P, cycleMass (src s q) (dst d p) (coupling J c) (join (X,P))) =
      configurationWeight s d p q J c X := by
  simp_rw [cycleMass_join]
  rw [← mul_sum,configurationWeight,← Fintype.prod_sum
    (fun i R => sourceParityMass s d J (jointSource p q X i) R)]
  simp_rw [sum_sourceParityMass]
  rfl

theorem sum_cycleMass_eq :
    (∑ Q, cycleMass (src s q) (dst d p) (coupling J c) Q) =
      ∑ X, configurationWeight s d p q J c X := by
  rw [← join.sum_comp (cycleMass (src s q) (dst d p) (coupling J c)),Fintype.sum_prod_type]
  exact sum_congr rfl fun X _ => sum_cycleMass_join s d p q J c X

def oddWeight (j : Fin 4) :=
  orderedMeasuredEventMass (cycleMass (src s q) (dst d p) (coupling J c))
    (fun Q => seamCharge Q (swap j) ≠ 0)

theorem oddWeight_eq (j : Fin 4) :
    oddWeight s d p q J c j =
      ∑ X : Fin 4 → I → Bool, if (∑ u, binaryBit (X j u)) ≠ 0 then
        configurationWeight s d p q J c X else 0 := by
  rw [oddWeight,orderedMeasuredEventMass,← join.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun X _ => ?_
  simp only [seamCharge_join, sum_ite_irrel,sum_const_zero,sum_cycleMass_join]

variable {J c}

theorem jointWeight_nonneg (hc : 0 ≤ c) : 0 ≤ jointWeight c X := by
  refine prod_nonneg fun i _ => simonWeight_nonneg _ (fun u => ?_) _
  rw [Function.comp_apply,Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (hc u)) (Real.cosh_pos _).le

theorem tileWeight_nonneg (hJ : 0 ≤ J) (i : Fin 4) : 0 ≤ tileWeight s d p q J X i :=
  simonSourceSum_tanh_nonneg s d hJ _

end FourTiles

end TFIMCKG
