module

public import TFIMCKG.NewResults.Tile.Separated

/-!
# Common joint parity and physical crossings

Appendix J.6.2 and J.6.3, L5195–5202. All four joints have the
same parity. If it is odd, the original graph has an occupied
internal passage from an input to an output on each tile.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E I : Type} [Fintype V] [Fintype E]

theorem sum_binaryFiberSum (s : E → V) (w : E → SimonBit) :
    ∑ v, binaryFiberSum s w v = ∑ e, w e := by
  simp only [binaryFiberSum_apply,sum_filter]
  rw [sum_comm]
  simp

theorem sum_binaryIncidence (s d : E → V) (w : E → SimonBit) :
    ∑ v, binaryIncidence s d w v = 0 := by
  simp only [binaryIncidence,LinearMap.add_apply,Pi.add_apply,sum_add_distrib,
    sum_binaryFiberSum,ZModModule.add_self]

namespace FourTiles
variable [Fintype I] (s d : E → V) (p q : I → V)
  {X : Fin 4 → I → Bool} {P : Fin 4 → E → Bool}

theorem joint_parity
    (hp : binaryIncidence (src s q) (dst d p) (binaryBit ∘ join (X,P)) = 0)
    (i j : Fin 4) :
    ∑ u, binaryBit (X i u) = ∑ u, binaryBit (X j u) := by
  let f (i : Fin 4) := ∑ u, binaryBit (X i u)
  have he (i : Fin 4) : f ((finRotate 4).symm i) = f i := by
    have h := sum_binaryIncidence s d (binaryBit ∘ P i)
    rw [(even_join_iff s d p q X P).mp hp i] at h
    simp only [jointSource,incoming,outgoing,Pi.add_apply,sum_add_distrib,sum_binaryFiberSum] at h
    exact sub_eq_zero.mp (by rw [ZModModule.sub_eq_add]; exact h)
  have h₁ : f 0 = f 1 := he 1
  have h₂ : f 1 = f 2 := he 2
  have h₃ : f 2 = f 3 := he 3
  have hz (k : Fin 4) : f k = f 0 := by
    fin_cases k
    · rfl
    · exact h₁.symm
    · exact (h₁.trans h₂).symm
    · exact ((h₁.trans h₂).trans h₃).symm
  exact (hz i).trans (hz j).symm

theorem sector_of_configuration_ne {J : E → ℝ} {c : I → ℝ}
    (hx : configurationWeight s d p q J c X ≠ 0) (i j : Fin 4) :
    ∑ u, binaryBit (X i u) = ∑ u, binaryBit (X j u) := by
  rw [← sum_cycleMass_join] at hx
  obtain ⟨P,_,hP⟩ := exists_ne_zero_of_sum_ne_zero hx
  refine joint_parity s d p q (P := P) ?_ i j
  by_contra hn
  exact hP (ite_eq_right hn)

theorem joint_odd_connection
    (hp : binaryIncidence (src s q) (dst d p) (binaryBit ∘ join (X,P)) = 0)
    {j : Fin 4} (hj : (∑ u, binaryBit (X j u)) ≠ 0) (i : Fin 4) :
    PortConnection s d (Set.range p) (Set.range q) (P i) := by
  refine portConnection_of_not_admitsSource s d
    (binaryFiberSum_mem_range p (binaryBit ∘ X ((finRotate 4).symm i)))
    (binaryFiberSum_mem_range q (binaryBit ∘ X i))
    ((even_join_iff s d p q X P).mp hp i) ?_
  rintro ⟨T,_,ht⟩
  have h := sum_binaryIncidence s d (binaryBit ∘ T)
  rw [ht,sum_binaryFiberSum] at h
  exact hj ((joint_parity s d p q hp j i).trans h)

end FourTiles
end TFIMCKG
