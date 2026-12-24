module

public import TFIMCKG.NewResults.Tile.Block

/-!
# Rotating the four copies

Appendix J.6.3 and J.8.1, L5211 and L5290. Rotation permutes the
copies without moving any time label. The parity mass of an internal
event is independent of the specified copy.
-/

@[expose] public noncomputable section
namespace TFIMCKG
namespace FourTiles
open Finset
open scoped Classical

variable {V E I : Type}

def rotate : Equiv.Perm (FourEdges E I) :=
  Equiv.sumCongr (Equiv.prodCongr (finRotate 4) (Equiv.refl E))
    (Equiv.prodCongr (finRotate 4) (Equiv.refl I))

theorem coupling_rotate (J : E → ℝ) (c : I → ℝ) (e : FourEdges E I) :
    coupling J c (rotate e) = coupling J c e := by
  rcases e with ⟨_,_⟩|⟨_,_⟩ <;> rfl

theorem rotate_join (X : Fin 4 → I → Bool) (P : Fin 4 → E → Bool) :
    join (X,P) ∘ rotate = join (X ∘ finRotate 4,P ∘ finRotate 4) := by
  funext e
  rcases e with ⟨_,_⟩|⟨_,_⟩ <;> rfl

theorem rotate_constant (f : Fin 4 → ℝ) (h : ∀ i, f i = f (finRotate 4 i)) (i j : Fin 4) :
    f i = f j := by
  have h₁ : f 0 = f 1 := h 0
  have h₂ : f 1 = f 2 := h 1
  have h₃ : f 2 = f 3 := h 2
  have hz (k : Fin 4) : f k = f 0 := by
    fin_cases k
    · rfl
    · exact h₁.symm
    · exact (h₁.trans h₂).symm
    · exact ((h₁.trans h₂).trans h₃).symm
  exact (hz i).trans (hz j).symm

variable [Fintype E] [Fintype I] (s d : E → V) (p q : I → V) (J : E → ℝ) (c : I → ℝ)

theorem cycleMass_rotate (Q : FourEdges E I → Bool) :
    cycleMass (src s q) (dst d p) (coupling J c) (Q ∘ rotate) =
      cycleMass (src s q) (dst d p) (coupling J c) Q := by
  obtain ⟨⟨X,P⟩,rfl⟩ := join.surjective Q
  rw [rotate_join,cycleMass_join,cycleMass_join]
  apply congrArg₂ (· * ·)
  · exact Equiv.prod_comp (finRotate 4) (fun i => simonWeight (Real.tanh ∘ c) (binaryBit ∘ X i))
  refine Fintype.prod_equiv (finRotate 4) _ _ fun i => ?_
  simp only [jointSource,incoming,outgoing,Function.comp_apply,
    Equiv.apply_symm_apply,Equiv.symm_apply_apply]

theorem mass_inside_eq (A : (E → Bool) → Prop) (i j : Fin 4) :
    orderedMeasuredEventMass (cycleMass (src s q) (dst d p) (coupling J c))
        (fun Q => A (inside Q i)) =
    orderedMeasuredEventMass (cycleMass (src s q) (dst d p) (coupling J c))
        (fun Q => A (inside Q j)) := by
  refine rotate_constant (fun k => orderedMeasuredEventMass
    (cycleMass (src s q) (dst d p) (coupling J c)) (fun Q => A (inside Q k))) ?_ i j
  intro k
  symm
  unfold orderedMeasuredEventMass
  refine Fintype.sum_equiv (Equiv.arrowCongr rotate.symm (Equiv.refl Bool)) _ _ fun Q => ?_
  change (if A (inside Q (finRotate 4 k)) then _ else _) =
    if A (inside (Q ∘ rotate) k) then cycleMass _ _ _ (Q ∘ rotate) else 0
  rw [cycleMass_rotate]
  rfl

end FourTiles

end TFIMCKG
