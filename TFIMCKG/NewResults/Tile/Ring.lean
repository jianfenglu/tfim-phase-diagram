module

public import TFIMCKG.NewResults.Tile.Compare

/-!
# Four copies joined by ordinary bonds

Appendix J.6.2, L5184–5198. A joint bond goes from the outgoing
port of copy i to the incoming port of the next copy. The copies
keep distinct sites even when their port labels coincide.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

abbrev FourEdges (E I : Type) := (Fin 4 × E) ⊕ (Fin 4 × I)

namespace FourTiles
variable {V E I : Type}

def src (s : E → V) (q : I → V) : FourEdges E I → Fin 4 × V
  | .inl (i,e) => (i,s e)
  | .inr (i,u) => (i,q u)

def dst (d : E → V) (p : I → V) : FourEdges E I → Fin 4 × V
  | .inl (i,e) => (i,d e)
  | .inr (i,u) => (finRotate 4 i,p u)

def coupling (J : E → ℝ) (c : I → ℝ) : FourEdges E I → ℝ
  | .inl (_,e) => J e
  | .inr (_,u) => c u

theorem coupling_nonneg {J : E → ℝ} {c : I → ℝ} (hJ : 0 ≤ J) (hc : 0 ≤ c) :
    0 ≤ coupling J c := by
  rintro (⟨_,e⟩ | ⟨_,u⟩)
  · exact hJ e
  exact hc u

def swap (j : Fin 4) : FourEdges E I → Bool
  | .inl _ => false
  | .inr (i,_) => decide (i = j)

def join : ((Fin 4 → I → Bool) × (Fin 4 → E → Bool)) ≃ (FourEdges E I → Bool) where
  toFun X
    | .inl (i,e) => X.2 i e
    | .inr (i,u) => X.1 i u
  invFun P := (fun i u => P (.inr (i,u)),fun i e => P (.inl (i,e)))
  left_inv _ := rfl
  right_inv P := by funext e; rcases e with ⟨_,_⟩ | ⟨_,_⟩ <;> rfl

variable [Fintype E] [Fintype I]
  (s d : E → V) (p q : I → V) (X : Fin 4 → I → Bool) (P : Fin 4 → E → Bool)

def incoming (i : Fin 4) := binaryFiberSum p (binaryBit ∘ X ((finRotate 4).symm i))

def outgoing (i : Fin 4) := binaryFiberSum q (binaryBit ∘ X i)

def jointSource (i : Fin 4) := incoming p X i + outgoing q X i

theorem seamCharge_join (j : Fin 4) :
    seamCharge (join (X,P)) (swap j) = ∑ u, binaryBit (X j u) := by
  rw [seamCharge,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [join,Equiv.coe_fn_mk,swap,binaryBit, Bool.false_eq_true,↓reduceIte,
    decide_eq_true_eq, mul_ite,mul_zero,mul_one,sum_const_zero,zero_add]
  simp only [sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,↓reduceIte]
  rfl

private theorem split_fiber (f : Equiv.Perm (Fin 4)) (i : Fin 4)
    (p : I → V) (v : V) [DecidableEq V] :
    (∑ j, ∑ u, if (f j,p u) = (i,v) then binaryBit (X j u) else 0) =
      binaryFiberSum p (binaryBit ∘ X (f.symm i)) v := by
  rw [binaryFiberSum_apply]
  simp only [Prod.mk.injEq,← Equiv.eq_symm_apply,ite_and,
    sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,↓reduceIte,sum_filter,
    Function.comp_apply]

theorem binaryIncidence_join (i : Fin 4) (v : V) :
    binaryIncidence (src s q) (dst d p) (binaryBit ∘ join (X,P)) (i,v) =
      binaryIncidence s d (binaryBit ∘ P i) v + jointSource p q X i v := by
  rw [binaryIncidence_apply,sum_filter,sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,src,dst,Function.comp_apply,join,Equiv.coe_fn_mk]
  erw [split_fiber P (Equiv.refl _) i s v,split_fiber X (Equiv.refl _) i q v,
    split_fiber P (Equiv.refl _) i d v,split_fiber X (finRotate 4) i p v]
  simp only [binaryIncidence,LinearMap.add_apply,Pi.add_apply,jointSource,incoming,outgoing,
    show (Equiv.refl (Fin 4)).symm i = i from rfl]
  abel

theorem even_join_iff :
    binaryIncidence (src s q) (dst d p) (binaryBit ∘ join (X,P)) = 0 ↔
    ∀ i, binaryIncidence s d (binaryBit ∘ P i) = jointSource p q X i := by
  have h (a b : SimonBit) : a+b = 0 ↔ a = b := by
    rw [← ZModModule.sub_eq_add,sub_eq_zero]
  simp only [funext_iff, Prod.forall, Pi.zero_apply, binaryIncidence_join,h]

end FourTiles

end TFIMCKG
