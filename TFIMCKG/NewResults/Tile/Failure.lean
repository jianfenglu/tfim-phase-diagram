module

public import TFIMCKG.NewResults.Tile.FK
import TFIMCKG.NewResults.Charge.Peel

/-!
# A fourth-power FK bound from the separated port mass

Appendix J.8.1, L5287–5290. The internal test can be any increasing
event forced by an actual port passage on positive-weight graphs.
Rotation here is an equality of marginal laws.
-/

@[expose] public noncomputable section
namespace TFIMCKG
namespace FourTiles
open Finset
open scoped Classical

variable {V E I : Type} [Fintype E] [Fintype I] [Fintype V]
  (s d : E → V) (p q : I → V) (J : E → ℝ) (c : I → ℝ) (A : (E → Bool) → Prop)

def fkFailure (i : Fin 4) :=
  fkFreeAverage (src s q) (dst d p) (coupling J c)
    (fun U => @ite ℝ (¬ A (inside U i)) (Classical.propDecidable _) 1 0)

variable {J c}

theorem fkFailure_eq (hJ : 0 ≤ J) (hc : 0 ≤ c) (i j : Fin 4) :
    fkFailure s d p q J c A i = fkFailure s d p q J c A j := by
  let _ : DecidableEq (FourEdges E I) := fun a b => Classical.propDecidable (a = b)
  let T : Equiv.Perm (FourEdges E I → Bool) := Equiv.arrowCongr rotate.symm (Equiv.refl Bool)
  have ht (ω) : bernoulliProductMass (Real.tanh ∘ coupling J c) (T ω) =
      bernoulliProductMass (Real.tanh ∘ coupling J c) ω := by
    refine Fintype.prod_equiv rotate _ _ fun e => ?_
    change bernoulliBitMass (Real.tanh (coupling J c e)) (ω (rotate e)) =
      bernoulliBitMass (Real.tanh (coupling J c (rotate e))) (ω (rotate e))
    rw [coupling_rotate]
  refine rotate_constant (fkFailure s d p q J c A) ?_ i j
  intro k
  unfold fkFailure
  rw [← cycleMass_augment_eq_fkFreeAverage _ _ (coupling_nonneg hJ hc),
    ← cycleMass_augment_eq_fkFreeAverage _ _ (coupling_nonneg hJ hc)]
  refine congrArg₂ (fun x y : ℝ => x / y) ?_ rfl
  rw [← Equiv.sum_comp T]
  refine sum_congr rfl fun P _ => ?_
  rw [show cycleMass (src s q) (dst d p) (coupling J c) (T P) =
    cycleMass (src s q) (dst d p) (coupling J c) P from cycleMass_rotate s d p q J c P]
  rw [← Equiv.sum_comp T]
  refine congrArg _ (sum_congr rfl fun ω _ => ?_)
  rw [ht]
  rfl

theorem fkFailure_pow_four_le (hJ : 0 ≤ J) (hc : 0 ≤ c) (hm : Monotone A)
    (ha : ∀ P, (∀ e, P e = true → J e ≠ 0) →
        PortConnection s d (Set.range p) (Set.range q) P → A P) (i : Fin 4) :
    fkFailure s d p q J c A i ^ 4 ≤ separated s d p q J c / total s d p q J c := by
  let B (j : Fin 4) (U : FourEdges E I → Bool) := ¬ A (inside U j)
  have hb (j : Fin 4) : Antitone (B j) := by
    intro U T h ht hu
    exact ht (hm (show inside U j ≤ inside T j from fun _ => h _) hu)
  have he : fkFailure s d p q J c A i ^ 4 =
      ∏ j : Fin 4, fkFreeAverage (src s q) (dst d p) (coupling J c)
        (fun U => @ite ℝ (B j U) (Classical.propDecidable _) 1 0) := by
    change _ = ∏ j, fkFailure s d p q J c A j
    rw [prod_congr rfl (g := fun _ => fkFailure s d p q J c A i)
      (fun j _ => fkFailure_eq s d p q A hJ hc j i),prod_const,card_univ,Fintype.card_fin]
  rw [he]
  refine (fkFreeAverage_failures (src s q) (dst d p) (coupling_nonneg hJ hc) B hb).trans ?_
  let C (U : FourEdges E I → Bool) := ∀ j, B j U
  have hd : Antitone C := fun _ _ h h' j => hb j h (h' j)
  have hn (P : FourEdges E I → Bool)
      (hP : cycleMass (src s q) (dst d p) (coupling J c) P ≠ 0)
      (ht : C P) (j : Fin 4) : ¬ passage s d p q j P := by
    intro hp
    exact ht j (ha (inside P j) (fun e hu =>
      coupling_ne_zero_of_cycleMass_ne_zero (src s q) (dst d p) _ P hP
        (e := .inl (j,e)) hu) hp)
  have hle := fkFreeAverage_failure_le (src s q) (dst d p) (coupling_nonneg hJ hc)
    C (fun P => ∀ j, ¬ passage s d p q j P) hd hn
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (no_passage_le_separated s d p q hJ hc) (total_pos s d p q).le)
  convert hle using 2
  · funext U
    simp [C]
  · rfl

end FourTiles

end TFIMCKG
