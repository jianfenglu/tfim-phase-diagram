module
public import TFIMCKG.OrderedAnnulusBottomSupport

/-! Normalized FK gluing of path certificates all confined by one
fixed physical bond mask. The mask acts on events only, never on
the original conditional probability or its partition function. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {E V G : Type*} [Fintype E] [Fintype V] [Fintype G]

theorem orderedFKExteriorSlice_maskedChain_ge
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (hJ : ∀ e, 0 ≤ J e) (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) b)
    (mask : (E → Bool) → E → Bool)
    (hMask : Monotone mask) (L : ℕ) (path : ℕ → V) (p : ℕ → ℝ) (hp : ∀ i < L, 0 ≤ p i)
    (hRate : ∀ i < L, p i ≤
      orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b)) (fun a =>
          fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) (path i) (path (i+1)))) :
    (∏ i ∈ Finset.range L,p i) ≤
      orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b))
        (fun a => fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) (path 0) (path L)) := by
  let W := fun a => fkBoundarySliceWeight s d J (a,b)
  have hW (a) : 0 ≤ W a := fkFreeBondMarginal_nonneg s d J hJ _
  have hSM (u v : E → Bool) : W u * W v ≤ W (u⊓v)*W (u⊔v) := by
    have h := fkBoundarySliceWeight_logSupermodular s d J hJ (u,b) (v,b)
    change W u * W v ≤ fkBoundarySliceWeight s d J (u⊓v,b⊓b) *
      fkBoundarySliceWeight s d J (u⊔v,b⊔b) at h
    simpa only [inf_idem,sup_idem] using h
  let A (i : ℕ) (a : E → Bool) :=
    fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) (path i) (path (i+1))
  have h := orderedFKWeightedEvent_all_increasing_ge W hW hb hSM (Finset.range L) A
    (by intro i hi u v h; exact fkIntrinsicConnected_mono (hMask h))
    p (fun i hi => hp i (Finset.mem_range.mp hi)) (fun i hi => hRate i (Finset.mem_range.mp hi))
  apply h.trans (orderedFKWeightedEvent_mono W hW ?_)
  intro a ha
  have hh (i : ℕ) (hi : i ≤ L) :
      fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) (path 0) (path i) := by
    induction i with
    | zero => exact Relation.EqvGen.refl _
    | succ i ih =>
      exact Relation.EqvGen.trans _ _ _ (ih (by omega)) (ha i (Finset.mem_range.mpr (by omega)))
  exact hh L le_rfl

end TFIMCKG
