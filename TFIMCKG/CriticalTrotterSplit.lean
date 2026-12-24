module
public import TFIMCKG.CriticalPinnedGhostGraph
public import TFIMCKG.FKGraphIsometry

/-! The actual periodic Trotter graph of a spatial cut is the finite
three-part Ising graph, with a crossing edge for each spatial cut edge
and each time slice. The permanent field ghost remains on the exterior. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V U E G I H : Type*}
variable [Fintype V] [Fintype U] [Fintype E] [Fintype G] [Fintype I] [Fintype H]

abbrev TwoPartGhostEdge (V U E G I H : Type*) (M : ℕ) :=
  (GraphFKEdge V E M ⊕ GhostTrotterEdge U G H M) ⊕ (I × Fin (M+1))

def ghostPeriodicSplitVertex (V U : Type*) (M : ℕ) :
    GhostTrotterVertex (V ⊕ U) M ≃ (GraphFKVertex V M ⊕ GhostTrotterVertex U M) :=
  (Equiv.sumCongr (Equiv.sumProdDistrib V U (Fin (M+1))) (Equiv.refl Unit)).trans
    (Equiv.sumAssoc _ _ _)

def ghostPeriodicSplitEdge (V U E G I H : Type*) (M : ℕ) :
    GhostTrotterEdge (V ⊕ U) ((E ⊕ G) ⊕ I) H M ≃ TwoPartGhostEdge V U E G I H M where
  toFun
  | .inl (.inl (.inl (.inl e),t)) => .inl (.inl (.inl (e,t)))
  | .inl (.inl (.inl (.inr e),t)) => .inl (.inr (.inl (.inl (e,t))))
  | .inl (.inl (.inr e,t)) => .inr (e,t)
  | .inl (.inr (.inl x,t)) => .inl (.inl (.inr (x,t)))
  | .inl (.inr (.inr x,t)) => .inl (.inr (.inl (.inr (x,t))))
  | .inr e => .inl (.inr (.inr e))
  invFun
  | .inl (.inl (.inl (e,t))) => .inl (.inl (.inl (.inl e),t))
  | .inl (.inr (.inl (.inl (e,t)))) => .inl (.inl (.inl (.inr e),t))
  | .inr (e,t) => .inl (.inl (.inr e,t))
  | .inl (.inl (.inr (x,t))) => .inl (.inr (.inl x,t))
  | .inl (.inr (.inl (.inr (x,t)))) => .inl (.inr (.inr x,t))
  | .inl (.inr (.inr e)) => .inr e
  left_inv := by
    rintro ((⟨((e|e)|e),t⟩|⟨(v|u),t⟩)|e) <;> rfl
  right_inv := by
    rintro (((⟨e,t⟩|⟨v,t⟩)|((⟨e,t⟩|⟨u,t⟩)|e))|⟨e,t⟩) <;> rfl

abbrev fkConnectionProb {W A : Type*} [Fintype W] [Fintype A]
    (s d : A → W) (J : A → ℝ) (u v : W) :=
  fkFreeAverage s d J (fun a => if fkIntrinsicConnected s d a u v then 1 else 0)

def ghostTrotterMean (M : ℕ) (s d : E → V) (h : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (z : V) (t : Fin (M+1)) : ℝ :=
  fkConnectionProb (ghostTrotterSrc s h) (ghostTrotterDst d)
    (ghostTrotterStrength (V := V) M J g B) (.inr ()) (.inl (z,t))

/-- Exact finite-mesh DSS comparison for an actual spatial graph attached
to its exterior through the named boundary bonds, with static plus fields
on the exterior. This no longer assumes an abstract periodic time step. -/
theorem ghostTrotter_spatialExit (M : ℕ)
    (s d : E → V) (J : E → ℝ) (p q : G → U) (A : G → ℝ)
    (x : I → V) (y : I → U) (K : I → ℝ) (h : H → U) (B : H → ℝ)
    (g : ℝ) (hg : 0 < g) (o : V)
    (hJ : ∀ e, 0 ≤ J e) (hA : ∀ e, 0 ≤ A e)
    (hK : ∀ e, 0 ≤ K e) (hB : ∀ e, 0 ≤ B e)
    (hDSS : ∀ (v : GraphFKVertex V M) (t : ℝ) (F : GraphFKVertex V M → ℝ), 0 ≤ t →
      fkSpinFieldMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (F + fkSingleSiteField v t) (o,0) -
      fkSpinFieldMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (F - fkSingleSiteField v t) (o,0) ≤
      fkSpinFieldMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fkSingleSiteField v t) (o,0) -
      fkSpinFieldMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fkSingleSiteField v (-t)) (o,0)) :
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
  have hsplit := fkSplitBoundary_DSS_exit iSrc iDst iJ oSrc oDst oJ cSrc cDst cJ
    (o,0) (.inr ()) hi ho hc hDSS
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

end TFIMCKG
