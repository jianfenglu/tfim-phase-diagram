module

public import TFIMCKG.NewResults.Glue.Portion
public import TFIMCKG.NewResults.Glue.Nested

/-!
# One modification for an admissible orientation

Appendix J.7.2–4, L5238–5258. Apply both masks to the same modified
graph. If the branch bridge does not belong to the smaller mask, its
indicator is still preserved in the larger one at the original time.
-/

public noncomputable section
namespace TFIMCKG.Glue
open scoped Classical

variable {R E : Type} [Fintype R] [DecidableEq R] {M : ℕ}
  (s d : E → R) {U D D' : GraphFKEdge R E M → Bool}
  {H X Y A Q : Set (GraphFKVertex R M)} {x : GraphFKVertex R M}

theorem attempt (rank : GraphFKVertex R M → ℕ) (φ : R → Bool) (F : Finset R)
    (hd : D ≤ D') (hvert : ∀ v ∈ H, ∀ t, D (.inr (v.1,t)) = true)
    (hint : Internal (graphFKSrc s) (graphFKDst d) D H)
    (hx : X ⊆ H) (hr : Rods Prod.fst X) (hy : Rods Prod.fst Y) (ha : Rods Prod.fst A)
    (hc : PortConnection (graphFKSrc s) (graphFKDst d) X Y (U ⊓ D))
    (hf : ¬ Joined (graphFKSrc s) (graphFKDst d) (U ⊓ D) (U ⊓ D') A X Y)
    (hp : Portion (graphFKSrc s) (graphFKDst d) (U ⊓ D) (U ⊓ D') A H Q x)
    (ht : Transverse (graphFKSrc s) (graphFKDst d) Prod.fst (U ⊓ D) X Y Q)
    (hm : ¬ reachesPort (graphFKSrc s) (graphFKDst d) X (U ⊓ D) x)
    (hF : ∀ q ∈ Q, q.1 ∉ F) :
    ∃ z ∉ F, ∃ (B : Set (E × Fin (M+1))) (b : Bool),
      (∀ j ∈ B, U (.inl j) = true ∧ (s j.1 = z ∨ d j.1 = z)) ∧
      let W := refreshRod s d z B U
      Identifies (graphFKSrc s) (graphFKDst d) Prod.fst rank (W ⊓ D) (W ⊓ D')
        (Function.update φ z b) A X Y z := by
  have hle : U ⊓ D ≤ U ⊓ D' := inf_le_inf_left _ hd
  have hi : Internal (graphFKSrc s) (graphFKDst d) (U ⊓ D) H :=
    fun e he => hint e (Bool.and_eq_true_iff.mp he).2
  obtain ⟨C,hC⟩ := Crossing.exists rank φ hy hc
  have hcross : ∃ v ∈ X, To (graphFKSrc s) (graphFKDst d) (U ⊓ D) C v Y := by
    obtain ⟨v,hv,hv'⟩ := hC
    exact ⟨v,hv.1.1,hv'.path⟩
  obtain ⟨q,hq,w,hw,he⟩ := ht C hcross
  obtain ⟨j,a,hj⟩ := hp.arrival hle hi hx ha hr hf hm hC hq hw he
  let L := {e | e = j ∧ D j = true}
  have hl : ∀ e ∈ L, leads (graphFKSrc s) (graphFKDst d) Prod.fst (U ⊓ D) q.1 e a := by
    rintro e ⟨rfl,hD⟩
    obtain ⟨ha,w,hw,hj',hj''⟩ := hj.enters
    exact ⟨ha,w,hw,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hj').1,hD⟩,hj''⟩
  obtain ⟨G,b,hg,hLG,hrep⟩ := hC.repair hy hle hf hj hl
  obtain ⟨hg',h,h'⟩ := nested_patch s d D D' U q.1 G j hd (hvert q (hp.inside hq))
    hg hj.enters.good (fun h => hLG ⟨rfl,h⟩)
  exact ⟨q.1,hF q hq,_,b,refreshRod_retained s d D' U q.1 (insert j G) hg',hrep _ _ h h'⟩

end TFIMCKG.Glue
