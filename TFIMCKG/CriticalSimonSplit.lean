module
public import TFIMCKG.CriticalSimonInduced
/-! Simon–Lieb on a split finite graph with an arbitrary exterior target,
in particular the permanent positive-field ghost on the exterior. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem fkConnectionProb_symm {V E : Type*} [Fintype V] [Fintype E]
    (s d : E → V) (J : E → ℝ) (x y : V) :
    fkConnectionProb s d J x y = fkConnectionProb s d J y x := by
  unfold fkConnectionProb
  have he (f : E → Bool) : fkIntrinsicConnected s d f x y ↔ fkIntrinsicConnected s d f y x :=
    ⟨Relation.EqvGen.symm _ _,Relation.EqvGen.symm _ _⟩
  simp_rw [he]

theorem simonLieb_split {V U E G I : Type*}
    [Fintype V] [Fintype U] [Fintype E] [Fintype G] [Fintype I]
    (s d : E → V) (p q : G → U) (x : I → V) (y : I → U)
    (J : E → ℝ) (B : G → ℝ) (C : I → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hB : ∀ e, 0 ≤ B e) (hC : ∀ e, 0 ≤ C e)
    (o : V) (z : U) :
    let S := fkSplitBoundarySrc s p x
    let D := fkSplitBoundaryDst d q y
    let W := Sum.elim (Sum.elim J B) C
    fkConnectionProb S D W (.inr z) (.inl o) ≤
      ∑ e : I, Real.tanh (C e) * fkConnectionProb s d J o (x e) *
        fkConnectionProb S D W (.inr z) (.inr (y e)) := by
  intro S D W
  let f : V ↪ V ⊕ U := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
  let i : E ↪ (E ⊕ G) ⊕ I := ⟨fun e => .inl (.inl e),fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
  let A : Set (V ⊕ U) := Set.range f
  have h_in (v : V) : Sum.inl v ∈ A := ⟨v,rfl⟩
  have h_out (u : U) : Sum.inr u ∉ A := by
    rintro ⟨v,h⟩
    change (Sum.inl v : V ⊕ U) = Sum.inr u at h
    cases h
  have hW (e : (E ⊕ G) ⊕ I) : 0 ≤ W e := by
    rcases e with ((e|e)|e)
    · exact hJ e
    · exact hB e
    · exact hC e
  have HH := simonLieb_finite S D A (h_in o) (h_out z) W hW
  rw [fkConnectionProb_symm S D W (.inr z) (.inl o)]
  refine HH.trans_eq ?_
  have hEnds (e : I) :
      simonInner S D A (.inr e) = .inl (x e) ∧ simonOuter S D A (.inr e) = .inr (y e) := by
    constructor
    · exact ite_eq_left (h_in (x e))
    · exact ite_eq_left (h_in (x e))
  let toEdge (e : I) : SimonCrossingEdge S D A :=
    ⟨.inr e,by
      unfold simonCrossing
      rw [(hEnds e).1,(hEnds e).2]
      exact ⟨h_in _,h_out _⟩⟩
  have hb : Function.Bijective toEdge := by
    constructor
    · intro e e' he
      exact Sum.inr.inj (congrArg Subtype.val he)
    · rintro ⟨((e|e)|e),he⟩
      · exfalso
        apply he.2
        have hx : S (.inl (.inl e)) ∈ A := h_in _
        rw [simonOuter_eq_dst S D A _ hx]
        exact h_in _
      · exfalso
        apply h_out (q e)
        have h := he.1
        have hx : S (.inl (.inr e)) ∉ A := h_out _
        rwa [simonInner_eq_dst S D A _ hx] at h
      · exact ⟨e,rfl⟩
  have hind (e : (E ⊕ G) ⊕ I) : e ∈ Set.range i ↔ S e ∈ A ∧ D e ∈ A := by
    rcases e with ((e|e)|e)
    · exact iff_of_true ⟨e,rfl⟩ ⟨h_in _,h_in _⟩
    · apply iff_of_false _ (fun h => h_out _ h.1)
      rintro ⟨x,h⟩
      change ((Sum.inl (Sum.inl x) : (E ⊕ G) ⊕ I) = Sum.inl (Sum.inr e)) at h
      cases h
    · apply iff_of_false _ (fun h => h_out _ h.2)
      rintro ⟨x,h⟩
      change ((Sum.inl (Sum.inl x) : (E ⊕ G) ⊕ I) = Sum.inr e) at h
      cases h
  let k := Equiv.ofBijective toEdge hb
  symm
  refine Fintype.sum_equiv k _ _ (fun e => ?_)
  change _ = Real.tanh (W (.inr e)) *
    fkConnectionProb S D (simonInsideWeight S D A W) (.inl o) (simonInner S D A (.inr e)) *
      fkConnectionProb S D W (simonOuter S D A (.inr e)) (.inr z)
  rw [(hEnds e).1,(hEnds e).2]
  rw [fkConnectionProb_symm S D W (.inr z) (.inr (y e))]
  have hinner := fkConnectionProb_inducedEmbedding f i s d S D J W
    (fun _ => rfl) (fun _ => Or.inl ⟨rfl,rfl⟩) hind o (x e)
  change fkConnectionProb S D (simonInsideWeight S D A W) (.inl o) (.inl (x e)) = _ at hinner
  rw [hinner]
  rfl

section Ghost
variable {V U E G I H : Type*}
variable [Fintype V] [Fintype U] [Fintype E] [Fintype G] [Fintype I] [Fintype H]

theorem ghostTrotter_spatialExit_simon (M : ℕ)
    (s d : E → V) (J : E → ℝ) (p q : G → U) (A : G → ℝ)
    (x : I → V) (y : I → U) (K : I → ℝ) (h : H → U) (B : H → ℝ)
    (g : ℝ) (hg : 0 < g) (o : V)
    (hJ : ∀ e, 0 ≤ J e) (hA : ∀ e, 0 ≤ A e)
    (hK : ∀ e, 0 ≤ K e) (hB : ∀ e, 0 ≤ B e) :
    let fSrc := fkSplitBoundarySrc s p x
    let fDst := fkSplitBoundaryDst d q y
    let fJ := Sum.elim (Sum.elim J A) K
    ghostTrotterMean M fSrc fDst (Sum.inr ∘ h) fJ B g (.inl o) 0 ≤
      ∑ z : I × Fin (M+1), Real.tanh (K z.1 / ((M:ℝ)+1)) *
        fkConnectionProb (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) (o,0) (x z.1,z.2) *
        ghostTrotterMean M fSrc fDst (Sum.inr ∘ h) fJ B g (.inr (y z.1)) 0 := by
  let fSrc := fkSplitBoundarySrc s p x
  let fDst := fkSplitBoundaryDst d q y
  let fJ := Sum.elim (Sum.elim J A) K
  let nSrc := ghostTrotterSrc (n := M) fSrc (Sum.inr ∘ h)
  let nDst := ghostTrotterDst (H := H) (n := M) fDst
  let nJ := ghostTrotterStrength (V:=V⊕U) M fJ g B
  let iSrc := graphFKSrc (M:=M) s
  let iDst := graphFKDst (M:=M) d
  let iJ := graphFKCoupling (V:=V) M J g
  let oSrc := ghostTrotterSrc (n:=M) p h
  let oDst := ghostTrotterDst (H:=H) (n:=M) q
  let oJ := ghostTrotterStrength (V:=U) M A g B
  let cSrc := fun z : I × Fin (M+1) => (x z.1,z.2)
  let cDst := fun z : I × Fin (M+1) => (Sum.inl (y z.1,z.2) : GhostTrotterVertex U M)
  let cJ := fun z : I × Fin (M+1) => K z.1 / ((M:ℝ)+1)
  let src := fkSplitBoundarySrc iSrc oSrc cSrc
  let dst := fkSplitBoundaryDst iDst oDst cDst
  let θ := Sum.elim (Sum.elim iJ oJ) cJ
  let ev := ghostPeriodicSplitVertex V U M
  let ee := ghostPeriodicSplitEdge V U E G I H M
  have hstr (e : GhostTrotterEdge (V ⊕ U) ((E ⊕ G) ⊕ I) H M) :
      nJ e = θ (ee e) := by
    rcases e with ((⟨((a|a)|a),t⟩|⟨(v|u),t⟩)|a)
    all_goals try rfl
    simp [nJ,θ,fJ,cJ,ee,ghostPeriodicSplitEdge,ghostTrotterStrength,graphFKCoupling]
  have he (e : GhostTrotterEdge (V ⊕ U) ((E ⊕ G) ⊕ I) H M) :
      ev (nSrc e) = src (ee e) ∧ ev (nDst e) = dst (ee e) := by
    rcases e with ((⟨((a|a)|a),t⟩|⟨(v|u),t⟩)|a)
    all_goals exact ⟨rfl,rfl⟩
  have hi : ∀ e, 0 ≤ iJ e := graphFKCoupling_nonneg M J g hg hJ
  have ho : ∀ e, 0 ≤ oJ e := by
    intro e
    cases e with
    | inl e => exact graphFKCoupling_nonneg M A g hg hA e
    | inr e => exact div_nonneg (hB e.1) (by positivity)
  have hc : ∀ e, 0 ≤ cJ e := fun e => div_nonneg (hK e.1) (by positivity)
  have hsplit := simonLieb_split iSrc iDst oSrc oDst cSrc cDst iJ oJ cJ
    hi ho hc (o,0) (.inr ())
  have hIso := fkFreeConnection_iso ev ee nSrc nDst nJ src dst θ hstr (fun e => Or.inl (he e))
  change fkConnectionProb nSrc nDst nJ (.inr ()) (.inl (.inl o,0)) ≤ _
  refine (hIso (.inr ()) (.inl (.inl o,0))).le.trans ?_
  change fkConnectionProb src dst θ (.inr (.inr ())) (.inl (o,0)) ≤ _
  refine hsplit.trans_eq ?_
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  symm
  have hh := hIso (.inr ()) (.inl (.inr (y z.1),z.2))
  trans fkConnectionProb nSrc nDst nJ (.inr ()) (.inl (.inr (y z.1),z.2))
  · exact (ghostTrotterConnection_eq_timeZero M fSrc fDst (Sum.inr ∘ h) fJ g B (.inr (y z.1)) z.2).symm
  · exact hh

end Ghost

end TFIMCKG
