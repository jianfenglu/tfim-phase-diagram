module

public import TFIMCKG.NewResults.Glue.Attempt
public import TFIMCKG.NewResults.Glue.Rate

/-!
# The one-rod gluing bound

Appendix J.7.1–4, (J.30), pp. 131–133, L5217–5258. A single ordinary
FK graph supplies the two nested masks, crossing and source family.
At most two orientations and one bit of priority are charged.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Glue
open scoped Classical

variable {R E : Type} [Fintype R] [Fintype E] [DecidableEq R] {M : ℕ}
  (s d : E → R) {J : E → ℝ} {K g : ℝ} {m : ℕ}
  (D D' : GraphFKEdge R E M → Bool) (H A X Y : Set (GraphFKVertex R M))

/-- The crossing exists but has not attached to the source. -/
def rodGlueFailure (m : ℕ) (U : GraphFKEdge R E M → Bool) : Prop :=
  PortConnection (graphFKSrc s) (graphFKDst d) X Y (U ⊓ D) ∧
  Budget (graphFKSrc s) (graphFKDst d) Prod.fst (U ⊓ D) (U ⊓ D') A X Y H m ∧
  ¬ Joined (graphFKSrc s) (graphFKDst d) (U ⊓ D) (U ⊓ D') A X Y

/-- Includes every subevent, for example failures of a specified
constrained family whose path hitting number is at least m. -/
theorem rodGlue_bound (hJ : 0 ≤ J) (hg : 0 < g)
    (hz : ∀ z, (∑ e with s e = z ∨ d e = z, J e) ≤ 4*K)
    (hm : 1 ≤ m) (hd : D ≤ D')
    (hvert : ∀ v ∈ H, ∀ t, D (.inr (v.1,t)) = true)
    (hint : Internal (graphFKSrc s) (graphFKDst d) D H)
    (hx : X ⊆ H) (hy : Y ⊆ H)
    (ha : Rods Prod.fst A) (hr : Rods Prod.fst X) (ht : Rods Prod.fst Y)
    (F : (GraphFKEdge R E M → Bool) → Prop)
    (hF : ∀ U, F U → rodGlueFailure s d D D' H A X Y m U) :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun U => if F U then 1 else 0) ≤ 4 * Real.exp (8*K+2*g) / m := by
  let rank := Fin.val ∘ Fintype.equivFin (GraphFKVertex R M)
  have hrank : Function.Injective rank := Fin.val_injective.comp (Fintype.equivFin _).injective
  let V (z : R) (i : Bool) (φ : R → Bool) (W : GraphFKEdge R E M → Bool) :=
    Identifies (graphFKSrc s) (graphFKDst d) Prod.fst rank (W ⊓ D) (W ⊓ D') φ A
      (if i then Y else X) (if i then X else Y) z
  refine rodGlue_rate s d hJ hg hz hm F V (fun _ _ _ _ _ h h' => Identifies.unique hrank h h') ?_
  intro U hU φ S hs
  obtain ⟨hc,hb,hf⟩ := hF U hU
  obtain ⟨Q,x,hp,hT,hS⟩ := hb S hs
  have hle : U ⊓ D ≤ U ⊓ D' := inf_le_inf_left _ hd
  rcases hp.missing hle hf with h|h
  · obtain ⟨z,hn,B,b,hB,hv⟩ := attempt s d rank φ S hd hvert hint hx hr ht ha hc hf hp hT h hS
    exact ⟨z,hn,B,false,b,hB,hv⟩
  obtain ⟨z,hn,B,b,hB,hv⟩ := attempt s d rank φ S hd hvert hint hy ht hr ha hc.flip
    (fun h => hf (h.flip hle)) hp hT.flip h hS
  exact ⟨z,hn,B,true,b,hB,hv⟩

theorem rodGlue_nested (hJ : 0 ≤ J) (hg : 0 < g)
    (hz : ∀ z, (∑ e with s e = z ∨ d e = z, J e) ≤ 4*K)
    (hm : 1 ≤ m) (hd : D ≤ D')
    (hvert : ∀ v ∈ H, ∀ t, D (.inr (v.1,t)) = true)
    (hint : Internal (graphFKSrc s) (graphFKDst d) D H)
    (hx : X ⊆ H) (hy : Y ⊆ H)
    (ha : Rods Prod.fst A) (hr : Rods Prod.fst X) (ht : Rods Prod.fst Y) :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun U => if rodGlueFailure s d D D' H A X Y m U then 1 else 0) ≤
        32 * Real.exp (8*K+2*g) / m :=
  (rodGlue_bound s d D D' H A X Y hJ hg hz hm hd hvert hint hx hy ha hr ht _
    (fun _ => id)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le) (Nat.cast_nonneg _))

end TFIMCKG
