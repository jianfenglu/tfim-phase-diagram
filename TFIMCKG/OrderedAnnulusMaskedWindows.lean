module
public import TFIMCKG.OrderedAnnulusWindowFactors

/-! Entry and exit bridge windows with a single intrinsic route mask.
The physical orientation of either window may be reversed; the original
FK law and normalization remain unmasked. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {E V G : Type*} [Fintype E] [Fintype V] [Fintype G]

private theorem orderedFKExteriorSlice_maskedWindow_assoc
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (hJ : ∀ e, 0 ≤ J e) (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) b)
    (A B : (E → Bool) → Prop)
    (hA : ∀ ⦃v w⦄, v ≤ w → A v → A w)
    (hB : ∀ ⦃v w⦄, v ≤ w → B v → B w) :
    orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b)) A *
        orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b)) B ≤
      orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b))
        (fun a => A a ∧ B a) := by
  let w := fun a => fkBoundarySliceWeight s d J (a,b)
  have h (a c : E → Bool) : w a*w c ≤ w (a⊓c)*w (a⊔c) := by
    have ha := fkBoundarySliceWeight_logSupermodular s d J hJ (a,b) (c,b)
    change w a*w c ≤ fkBoundarySliceWeight s d J (a⊓c,b⊓b)*
      fkBoundarySliceWeight s d J (a⊔c,b⊔b) at ha
    simpa only [inf_idem,sup_idem] using ha
  exact orderedFKWeightedEvent_increasing_assoc w (fun _ => fkFreeBondMarginal_nonneg s d J hJ _) hb
    h A B hA hB

/-- The normalized joining rate is the intrinsic middle-path rate
and the temporal-clearance rate times the actual two bridge-window
factors. The two windows may be on the same physical bond; no
independence of the four increasing events is assumed. -/
theorem orderedFKExteriorSlice_joinMaskedWindows
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (hJ : ∀ e, 0 ≤ J e) (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) b)
    (mask : (E → Bool) → E → Bool) (hm : Monotone mask)
    (U T : V → Prop) (v₁ v₂ : V) (S₁ S₂ C : Finset E) (p : ℝ) (hp : 0 ≤ p)
    (old fresh : E → V)
    (hI : ∀ e ∈ S₁ ∪ S₂,
      (s (.inl e) = old e ∧ d (.inl e) = fresh e) ∨
        (d (.inl e) = old e ∧ s (.inl e) = fresh e))
    (hOpen : ∀ a e, e ∈ S₁ ∪ S₂ → a e = true → mask a e = true)
    (hS₁ : ∀ e ∈ S₁, U (old e)) (hS₂ : ∀ e ∈ S₂, T (old e))
    (hC₁ : ∀ w, orderedFKAllValue C true w → ∀ e ∈ S₁,
      fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask w) (fresh e) v₁)
    (hC₂ : ∀ w, orderedFKAllValue C true w → ∀ e ∈ S₂,
      fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask w) (fresh e) v₂)
    (hMid : p ≤ orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b))
      (fun a => fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) v₁ v₂)) :
    (1-Real.exp (-∑ e ∈ S₁,J (.inl e))) * (1-Real.exp (-∑ e ∈ S₂,J (.inl e))) *
        ((∏ e ∈ C, orderedFKOpenLower (J (.inl e))) * p) ≤
      orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b))
        (fun a => ∃ x y, U x ∧ T y ∧ fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) x y) := by
  let w := fun a => fkBoundarySliceWeight s d J (a,b)
  let A := orderedFKSomeOpen S₁
  let B := orderedFKSomeOpen S₂
  let D := orderedFKAllValue C true
  let P (a : E → Bool) := fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) v₁ v₂
  let r₁ := 1-Real.exp (-∑ e ∈ S₁,J (.inl e))
  let r₂ := 1-Real.exp (-∑ e ∈ S₂,J (.inl e))
  let c := ∏ e ∈ C, orderedFKOpenLower (J (.inl e))
  have hn (S : Finset E) : 0 ≤ 1-Real.exp (-∑ e ∈ S,J (.inl e)) := by
    apply sub_nonneg.mpr
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Finset.sum_nonneg (fun e _ => hJ (.inl e)))
  have hbump {a a' : E → Bool} (h : a ≤ a') (e : E) (ho : a e = true) : a' e = true := by
    have hx := h e
    cases et : a' e
    · exact ((by decide : ¬((true:Bool)≤false)) (by simpa only [ho,et] using hx)).elim
    · rfl
  have hSome (S : Finset E) : ∀ ⦃a a' : E → Bool⦄, a ≤ a' →
      orderedFKSomeOpen S a → orderedFKSomeOpen S a' := by
    rintro a a' h ⟨e,he,ho⟩
    exact ⟨e,he,hbump h e ho⟩
  have hD : ∀ ⦃a a'⦄, a ≤ a' → D a → D a' := by
    intro a a' h ho e he
    exact hbump h e (ho e he)
  have hP : ∀ ⦃a a'⦄, a ≤ a' → P a → P a' := by
    intro a a' h
    exact fkIntrinsicConnected_mono (hm h)
  have hAB := orderedFKExteriorSlice_maskedWindow_assoc s d J hJ b hb A B (hSome S₁) (hSome S₂)
  have hDP := orderedFKExteriorSlice_maskedWindow_assoc s d J hJ b hb D P hD hP
  have hLast := orderedFKExteriorSlice_maskedWindow_assoc s d J hJ b hb (fun a => A a ∧ B a)
    (fun a => D a ∧ P a)
    (by intro a a' h H; exact ⟨hSome S₁ h H.1,hSome S₂ h H.2⟩)
    (by intro a a' h H; exact ⟨hD h H.1,hP h H.2⟩)
  have hW (Q : (E → Bool) → Prop) : 0 ≤ orderedFKWeightedEvent w Q := by
    unfold orderedFKWeightedEvent
    exact div_nonneg (Finset.sum_nonneg (fun a _ => by
      split
      · exact fkFreeBondMarginal_nonneg s d J hJ _
      · exact le_rfl)) hb.le
  have hab : r₁*r₂ ≤ orderedFKWeightedEvent w (fun a => A a ∧ B a) :=
    (mul_le_mul (orderedFKExteriorSlice_someOpen_ge s d J hJ b hb S₁)
      (orderedFKExteriorSlice_someOpen_ge s d J hJ b hb S₂) (hn S₂) (hW A)).trans hAB
  have hdp : c*p ≤ orderedFKWeightedEvent w (fun a => D a ∧ P a) :=
    (mul_le_mul (orderedFKExteriorSlice_allOpen_ge s d J hJ b hb C) hMid hp (hW D)).trans hDP
  apply ((mul_le_mul hab hdp ?_ (hW _)).trans hLast).trans
    (orderedFKWeightedEvent_mono w (fun _ => fkFreeBondMarginal_nonneg s d J hJ _) ?_)
  · exact mul_nonneg (Finset.prod_nonneg (fun e _ => (orderedFKOpenLower_mem_Icc _ (hJ (.inl e))).1)) hp
  · rintro a ⟨⟨⟨e,he,ho⟩,⟨f,hf,hf'⟩⟩,hc,hm⟩
    have hEdge (u : E) (hu : u ∈ S₁ ∪ S₂) (hU : a u = true) :
        fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) (old u) (fresh u) := by
      rcases hI u hu with h|h
      · exact Relation.EqvGen.rel _ _ ⟨u,hOpen a u hu hU,h.1,h.2⟩
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨u,hOpen a u hu hU,h.2,h.1⟩)
    have h₁ := hEdge e (Finset.mem_union_left _ he) ho
    have h₂ := hEdge f (Finset.mem_union_right _ hf) hf'
    exact ⟨_,_,hS₁ e he,hS₂ f hf,Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ h₁ (hC₁ a hc e he)) hm)
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h₂ (hC₂ a hc f hf)))⟩

end TFIMCKG
