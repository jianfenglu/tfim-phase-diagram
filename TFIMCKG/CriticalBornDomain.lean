module
public import TFIMCKG.FKInducedDomain

/-! Actual Born correlations are monotone under a spatial graph embedding. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

def tfimDomainEdgeEquiv {L L' M : ℕ} {b b' : Boundary} {U G : Type*}
    (ev : Site L ⊕ U ≃ Site L') (ee : SpinSpatialBond L b ⊕ G ≃ SpinSpatialBond L' b') :
    (FKTrotterEdge L M b ⊕ ((G × Fin (M+1)) ⊕ (U × Fin (M+1)))) ≃ FKTrotterEdge L' M b' where
  toFun
    | .inl (.inl (e,t)) => .inl (ee (.inl e),t)
    | .inl (.inr (v,t)) => .inr (ev (.inl v),t)
    | .inr (.inl (e,t)) => .inl (ee (.inr e),t)
    | .inr (.inr (v,t)) => .inr (ev (.inr v),t)
  invFun
    | .inl (e,t) => match ee.symm e with
      | .inl e => .inl (.inl (e,t))
      | .inr e => .inr (.inl (e,t))
    | .inr (v,t) => match ev.symm v with
      | .inl v => .inl (.inr (v,t))
      | .inr v => .inr (.inr (v,t))
  left_inv := by
    rintro ((⟨a,t⟩|⟨a,t⟩)|(⟨a,t⟩|⟨a,t⟩)) <;> simp
  right_inv := by
    rintro (⟨a,t⟩|⟨a,t⟩)
    · have hw := ee.apply_symm_apply a
      rcases he : ee.symm a with (e|e) <;> simp [he] at hw ⊢ <;> simp [hw]
    · have hw := ev.apply_symm_apply a
      rcases he : ev.symm a with (e|e) <;> simp [he] at hw ⊢ <;> simp [hw]

def tfimDomainVertexEquiv {L L' M : ℕ} {U : Type*} (ev : Site L ⊕ U ≃ Site L') :
    FKTrotterVertex L M ⊕ (U × Fin (M+1)) ≃ FKTrotterVertex L' M :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr ev (Equiv.refl _))

theorem criticalBornCorrelation_le_of_bandGraph {L L' : ℕ} {b b' : Boundary}
    {U G : Type*} [Fintype U] [Fintype G]
    (ev : Site L ⊕ U ≃ Site L') (ee : SpinSpatialBond L b ⊕ G ≃ SpinSpatialBond L' b')
    (hsd : ∀ e : SpinSpatialBond L b,
      (ev (.inl (spinSpatialSrc e)) = spinSpatialSrc (ee (.inl e)) ∧
       ev (.inl (spinSpatialDst e)) = spinSpatialDst (ee (.inl e))) ∨
      (ev (.inl (spinSpatialSrc e)) = spinSpatialDst (ee (.inl e)) ∧
       ev (.inl (spinSpatialDst e)) = spinSpatialSrc (ee (.inl e))))
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) :
    criticalBornCorrelation L b K g x y ≤
      criticalBornCorrelation L' b' K g (ev (.inl x)) (ev (.inl y)) := by
  apply le_of_tendsto_of_tendsto' (fkTrotterSameTimeConnection_tendsto L b K g hg x y)
    (fkTrotterSameTimeConnection_tendsto L' b' K g hg (ev (.inl x)) (ev (.inl y)))
  intro M
  let V₀ := FKTrotterVertex L M
  let V₁ := U × Fin (M+1)
  let E₀ := FKTrotterEdge L M b
  let E₁ := (G × Fin (M+1)) ⊕ (U × Fin (M+1))
  let eV := tfimDomainVertexEquiv (M:=M) ev
  let eE := tfimDomainEdgeEquiv (M:=M) ev ee
  let s : E₀ → V₀ := fkTrotterSrc
  let d : E₀ → V₀ := fkTrotterDst
  let J : E₀ → ℝ := fkTrotterCoupling K g
  let tS : FKTrotterEdge L' M b' → FKTrotterVertex L' M := fkTrotterSrc
  let tD : FKTrotterEdge L' M b' → FKTrotterVertex L' M := fkTrotterDst
  let tJ : FKTrotterEdge L' M b' → ℝ := fkTrotterCoupling K g
  let X : E₁ → V₀ ⊕ V₁ := fun e => eV.symm (tS (eE (.inr e)))
  let Y : E₁ → V₀ ⊕ V₁ := fun e => eV.symm (tD (eE (.inr e)))
  let B : E₁ → ℝ := fun e => tJ (eE (.inr e))
  have h1 := fkConnectionProb_extend s d J X Y B
    (fkTrotterCoupling_nonneg hK hg)
    (fun e => fkTrotterCoupling_nonneg hK hg (eE (.inr e))) (x,0) (y,0)
  refine h1.trans_eq ?_
  have h2 : ∀ e, (Sum.elim J B : E₀ ⊕ E₁ → ℝ) e = tJ (eE e) := by
    rintro (e|e)
    · cases e <;> rfl
    · rfl
  have h3 : ∀ e,
      (eV (Sum.elim (Sum.inl ∘ s) X e) = tS (eE e) ∧
       eV (Sum.elim (Sum.inl ∘ d) Y e) = tD (eE e)) ∨
      (eV (Sum.elim (Sum.inl ∘ s) X e) = tD (eE e) ∧
       eV (Sum.elim (Sum.inl ∘ d) Y e) = tS (eE e)) := by
    rintro (e|e)
    · cases e with
      | inl e =>
        rcases e with ⟨e,t⟩
        rcases hsd e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · exact Or.inl ⟨Prod.ext h₁ rfl,Prod.ext h₂ rfl⟩
        · exact Or.inr ⟨Prod.ext h₁ rfl,Prod.ext h₂ rfl⟩
      | inr e =>
        rcases e with ⟨z,t⟩
        exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inl ⟨eV.apply_symm_apply _,eV.apply_symm_apply _⟩
  exact fkFreeConnection_iso eV eE _ _ _ tS tD tJ h2 h3 (.inl (x,0)) (.inl (y,0))
end TFIMCKG
