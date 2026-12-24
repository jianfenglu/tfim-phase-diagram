module
public import TFIMCKG.OrderedAnnulusRegularParents

/-! The deterministic forest contraction on literal old and new
cluster quotients. Overlapping joins need not be independent,
and a dying label disappears by the first-crossing argument. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {E V : Type*} [Fintype V]

theorem orderedAnnulusActiveLabels_forest_drop (s d : E → V) (R : V → Prop) (a : E → Bool)
    (Source FrontOld FrontNew : V → Prop)
    (hS : ∀ x, Source x → R x) (hF : ∀ x, FrontNew x → ¬R x)
    (hCross : ∀ e u v, a e = true → R u → ¬R v →
      ((s e = u ∧ d e = v) ∨ (d e = u ∧ s e = v)) → FrontOld u)
    (dying joining : Finset (Quotient (fkClusterSetoid s d (orderedAnnulusRegionMask s d R a))))
    (hD : dying ⊆ orderedAnnulusActiveLabels s d (orderedAnnulusRegionMask s d R a) Source FrontOld)
    (hJ : joining ⊆ orderedAnnulusActiveLabels s d (orderedAnnulusRegionMask s d R a) Source FrontOld)
    (hDJ : Disjoint dying joining)
    (parent : Quotient (fkClusterSetoid s d (orderedAnnulusRegionMask s d R a)) →
      Quotient (fkClusterSetoid s d (orderedAnnulusRegionMask s d R a)))
    (rank : Quotient (fkClusterSetoid s d (orderedAnnulusRegionMask s d R a)) → ℕ)
    (hParent : ∀ k ∈ joining, parent k ∈
      orderedAnnulusActiveLabels s d (orderedAnnulusRegionMask s d R a) Source FrontOld ∧
      rank (parent k) < rank k ∧
      ∃ x y, Quotient.mk (fkClusterSetoid s d (orderedAnnulusRegionMask s d R a)) x=k ∧
        Quotient.mk (fkClusterSetoid s d (orderedAnnulusRegionMask s d R a)) y=parent k ∧
        fkIntrinsicConnected s d a x y)
    (hDeath : ∀ k ∈ dying, ∃ x, R x ∧
      Quotient.mk (fkClusterSetoid s d (orderedAnnulusRegionMask s d R a)) x=k ∧
      ∀ e u v, R u → ¬R v →
        ((s e = u ∧ d e = v) ∨ (d e = u ∧ s e = v)) →
         fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R a) x u → a e = false) :
    (orderedAnnulusActiveLabels s d a Source FrontNew).card ≤
      (orderedAnnulusActiveLabels s d (orderedAnnulusRegionMask s d R a) Source FrontOld).card-
        (dying.card+joining.card) := by
  let old := orderedAnnulusActiveLabels s d (orderedAnnulusRegionMask s d R a) Source FrontOld
  let new := orderedAnnulusActiveLabels s d a Source FrontNew
  let f := orderedAnnulusCollapse s d R a
  let desc (k : Quotient (fkClusterSetoid s d (orderedAnnulusRegionMask s d R a))) :=
    if f k ∈ new then some (f k) else none
  apply orderedAnnulus_forest_count old dying joining new hD hJ hDJ parent rank desc
  · intro k hk
    obtain ⟨hP,hr,x,y,hx,hy,hh⟩ := hParent k hk
    refine ⟨hP,hr,?_⟩
    have he : f k=f (parent k) := by
      calc
        f k = f (Quotient.mk _ x) := congrArg f hx.symm
        _ = f (Quotient.mk _ y) := Quotient.sound hh
        _ = f (parent k) := congrArg f hy
    simp [desc,he]
  · intro k hk
    obtain ⟨x,hx,hX,h⟩ := hDeath k hk
    have he : f k ∉ new := by
      rw [← hX]
      exact orderedAnnulusActiveLabels_dies s d R a Source FrontNew x hx hF h
    simp [desc,he]
  · intro y hy
    have h := orderedAnnulusActiveLabels_predecessor s d R a Source FrontOld FrontNew hS hF hCross hy
    obtain ⟨k,hk,hf⟩ := Finset.mem_image.mp h
    refine ⟨k,hk,?_⟩
    change f k = y at hf
    simp [desc,hf,hy]

end TFIMCKG
