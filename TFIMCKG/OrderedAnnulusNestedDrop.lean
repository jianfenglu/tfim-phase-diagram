module
public import TFIMCKG.OrderedAnnulusPhysicalContraction
public import TFIMCKG.OrderedAnnulusMeshTerminal

/-! Use actual old and next exposed masks in the forest argument.
This prevents accidental reliance on joins through unread inner
paths, and crossing geometry is verified on the physical square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedAnnulusRegionMask_nested {E V : Type*} (s d : E → V)
    (R R' : V → Prop) (h : ∀ u, R u → R' u) (a : E → Bool) :
    orderedAnnulusRegionMask s d R (orderedAnnulusRegionMask s d R' a)=
      orderedAnnulusRegionMask s d R a := by
  funext e
  by_cases hA : R (s e) ∧ R (d e)
  · simp [orderedAnnulusRegionMask,hA,h _ hA.1,h _ hA.2]
  · simp [orderedAnnulusRegionMask,hA]

theorem orderedAnnulus_square_cross_noncorner {N H M : ℕ} (c : ℕ × ℕ) (j : ℕ)
    (e : OrderedAnnulusRectEdge N H M) (u v : OrderedAnnulusRectVertex N H M)
    (hu : j≤orderedAnnulusSiteRadius c u.1) (hv : orderedAnnulusSiteRadius c v.1<j)
    (hInc : (graphFKSrc orderedRectBondSrc e=u ∧ graphFKDst orderedRectBondDst e=v) ∨
      (graphFKDst orderedRectBondDst e=u ∧ graphFKSrc orderedRectBondSrc e=v)) :
    orderedAnnulusNoncorner c j u.1 := by
  have h := orderedAnnulusRadius_meshEdge c e
  have hs : orderedAnnulusSiteRadius c u.1≤orderedAnnulusSiteRadius c v.1+1 := by
    rcases hInc with ⟨h₁,h₂⟩|⟨h₂,h₁⟩
    · simpa only [h₁,h₂] using h.1
    · simpa only [h₁,h₂] using h.2
  exact orderedAnnulusInward_noncorner c j e u v hInc (by omega) hv

theorem orderedAnnulus_nested_forest_drop {E V : Type*} [Fintype V]
    (s d : E → V) (R R' : V → Prop) (hR : ∀ u, R u → R' u) (a w : E → Bool)
    (hMask : orderedAnnulusRegionMask s d R a=w)
    (Source FrontOld FrontNew : V → Prop)
    (hSource : ∀ u, Source u → R u) (hFront : ∀ u, FrontNew u → ¬R u)
    (hCross : ∀ e u v, a e=true → R u → ¬R v →
      ((s e=u ∧ d e=v) ∨ (d e=u ∧ s e=v)) → FrontOld u)
    (dying joining : Finset (Quotient (fkClusterSetoid s d w)))
    (hD : dying ⊆ orderedAnnulusActiveLabels s d w Source FrontOld)
    (hJ : joining ⊆ orderedAnnulusActiveLabels s d w Source FrontOld)
    (hDJ : Disjoint dying joining)
    (parent : Quotient (fkClusterSetoid s d w) → Quotient (fkClusterSetoid s d w))
    (rank : Quotient (fkClusterSetoid s d w) → ℕ)
    (hParent : ∀ k ∈ joining, parent k ∈ orderedAnnulusActiveLabels s d w Source FrontOld ∧
      rank (parent k)<rank k ∧ ∃ x y,
        Quotient.mk (fkClusterSetoid s d w) x=k ∧ Quotient.mk (fkClusterSetoid s d w) y=parent k ∧
        fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R' a) x y)
    (hDeath : ∀ k ∈ dying, ∃ x, R x ∧ Quotient.mk (fkClusterSetoid s d w) x=k ∧
      ∀ e u v, R u → ¬R v → ((s e=u ∧ d e=v) ∨ (d e=u ∧ s e=v)) →
        fkIntrinsicConnected s d w x u → a e=false) :
    (orderedAnnulusActiveLabels s d (orderedAnnulusRegionMask s d R' a) Source FrontNew).card ≤
      (orderedAnnulusActiveLabels s d w Source FrontOld).card-(dying.card+joining.card) := by
  let a' := orderedAnnulusRegionMask s d R' a
  have hm : orderedAnnulusRegionMask s d R a'=w :=
    (orderedAnnulusRegionMask_nested s d R R' hR a).trans hMask
  have hcross' : ∀ e u v, a' e=true → R u → ¬R v →
      ((s e=u ∧ d e=v) ∨ (d e=u ∧ s e=v)) → FrontOld u := by
    intro e u v he hU hV hI
    have hh := orderedAnnulusRegionMask_le s d R' a e
    rw [show orderedAnnulusRegionMask s d R' a e = true from he] at hh
    have he' : a e=true := by
      cases h : a e
      · exact False.elim ((by decide : ¬((true:Bool)≤false)) (h ▸ hh))
      · rfl
    exact hCross e u v he' hU hV hI
  have hd' : ∀ k ∈ dying, ∃ x, R x ∧ Quotient.mk (fkClusterSetoid s d w) x=k ∧
      ∀ e u v, R u → ¬R v → ((s e=u ∧ d e=v) ∨ (d e=u ∧ s e=v)) →
        fkIntrinsicConnected s d w x u → a' e=false := by
    intro z hz
    obtain ⟨x,hx,he,hD⟩ := hDeath z hz
    refine ⟨x,hx,he,?_⟩
    intro e u v hU hV hI hp
    simp [a',orderedAnnulusRegionMask,hD e u v hU hV hI hp]
  clear hMask hDeath hCross
  subst w
  exact orderedAnnulusActiveLabels_forest_drop s d R a' Source FrontOld FrontNew hSource hFront hcross'
    dying joining hD hJ hDJ parent rank hParent hd'

end TFIMCKG
