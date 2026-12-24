module
public import TFIMCKG.OrderedAnnulusAmbientEmbed
public import TFIMCKG.OrderedAnnulusRadius
public import TFIMCKG.OrderedAnnulusFreshFrontier

/-! Every moving annulus is placed as a literal centered subbox
of one ambient physical Trotter square. Radius, clocks, incidence
and all homogeneous edge strengths match exactly. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

structure OrderedAnnulusFit (N H cx cy j : ℕ) where
  leftFit : j ≤ cx
  rightFit : cx+j ≤ N
  bottomFit : j ≤ cy
  topFit : cy+j ≤ H

theorem orderedAnnulusFit_x {N H cx cy j : ℕ} (F : OrderedAnnulusFit N H cx cy j) :
    cx-j+2*j ≤ N := by have h₀ := F.leftFit; have h₁ := F.rightFit; omega

theorem orderedAnnulusFit_y {N H cx cy j : ℕ} (F : OrderedAnnulusFit N H cx cy j) :
    cy-j+2*j ≤ H := by have h₀ := F.bottomFit; have h₁ := F.topFit; omega

def orderedAnnulusAmbientSites {N H cx cy j : ℕ} (M : ℕ) (F : OrderedAnnulusFit N H cx cy j) :
    OrderedSquareMeshVertex j M ↪ OrderedAnnulusRectVertex N H M :=
  orderedRectTranslateMeshSites M (orderedAnnulusFit_x F) (orderedAnnulusFit_y F)

def orderedAnnulusAmbientBonds {N H cx cy j : ℕ} (M : ℕ) (F : OrderedAnnulusFit N H cx cy j) :
    OrderedSquareMeshEdge j M ↪ OrderedAnnulusRectEdge N H M :=
  orderedRectTranslateMeshBonds M (orderedAnnulusFit_x F) (orderedAnnulusFit_y F)

theorem orderedAnnulusAmbient_incidence {N H cx cy j : ℕ} (M : ℕ) (F : OrderedAnnulusFit N H cx cy j)
    (e : OrderedSquareMeshEdge j M) :
    orderedAnnulusAmbientSites M F (graphFKSrc orderedRectBondSrc e) =
      graphFKSrc orderedRectBondSrc (orderedAnnulusAmbientBonds M F e) ∧
    orderedAnnulusAmbientSites M F (graphFKDst orderedRectBondDst e) =
      graphFKDst orderedRectBondDst (orderedAnnulusAmbientBonds M F e) :=
  orderedRectTranslateMesh_incidence M (orderedAnnulusFit_x F) (orderedAnnulusFit_y F) e

theorem orderedAnnulusAmbient_strength {N H cx cy j : ℕ} (M : ℕ) (F : OrderedAnnulusFit N H cx cy j)
    (K g : ℝ) (e : OrderedSquareMeshEdge j M) :
    graphFKCoupling M (fun _ => K) g e =
      graphFKCoupling M (fun _ => K) g (orderedAnnulusAmbientBonds M F e) := by
  rcases e with e|e <;> rfl

theorem orderedAnnulusAmbient_radius {N H cx cy j : ℕ} (M : ℕ) (F : OrderedAnnulusFit N H cx cy j)
    (u : OrderedSquareMeshVertex j M) :
    orderedAnnulusSiteRadius (cx,cy) (orderedAnnulusAmbientSites M F u).1 =
      orderedAnnulusSiteRadius (j,j) u.1 := by
  obtain ⟨⟨x,y⟩,t⟩ := u
  have h₁ := F.leftFit
  have h₂ := F.bottomFit
  change max (max ((cx-j+x.val)-cx) (cx-(cx-j+x.val)))
      (max ((cy-j+y.val)-cy) (cy-(cy-j+y.val))) =
    max (max (x.val-j) (j-x.val)) (max (y.val-j) (j-y.val))
  omega

theorem orderedAnnulusAmbient_time {N H cx cy j : ℕ} (M : ℕ) (F : OrderedAnnulusFit N H cx cy j)
    (u : OrderedSquareMeshVertex j M) :
    (orderedAnnulusAmbientSites M F u).2=u.2 := rfl

theorem orderedAnnulusLocalInterior_radius_lt {j : ℕ} (u : OrderedRectSite (2*j) (2*j)) :
    orderedAnnulusSpatialInterior (j:=j) u ↔ orderedAnnulusSiteRadius (j,j) u<j := by
  unfold orderedAnnulusSpatialInterior orderedAnnulusSiteRadius
  omega

theorem orderedAnnulusAmbient_unread_fresh {N H cx cy j M : ℕ}
    (F : OrderedAnnulusFit N H cx cy j) (e : OrderedSquareMeshEdge j M)
    (h : ¬orderedAnnulusFrontierOld e)
    (x : orderedAnnulusRegionalEdges (graphFKSrc (M:=M) (@orderedRectBondSrc N H))
      (graphFKDst (@orderedRectBondDst N H)) (fun u => j ≤ orderedAnnulusSiteRadius (cx,cy) u.1) → Bool) :
    orderedFKDoesNotRead (fun ω => orderedAnnulusRegionalProfile
      (graphFKSrc (M:=M) (@orderedRectBondSrc N H)) (graphFKDst (@orderedRectBondDst N H))
      (fun u => j ≤ orderedAnnulusSiteRadius (cx,cy) u.1) ω = x) (orderedAnnulusAmbientBonds M F e) := by
  apply orderedAnnulusRegionalProfile_unread
  rintro ⟨hs,hd⟩
  obtain ⟨hiS,hiD⟩ := orderedAnnulusAmbient_incidence M F e
  rw [← hiS,orderedAnnulusAmbient_radius] at hs
  rw [← hiD,orderedAnnulusAmbient_radius] at hd
  apply h
  change (¬orderedAnnulusSpatialInterior (graphFKSrc orderedRectBondSrc e).1) ∧
    (¬orderedAnnulusSpatialInterior (graphFKDst orderedRectBondDst e).1)
  rw [orderedAnnulusLocalInterior_radius_lt,orderedAnnulusLocalInterior_radius_lt]
  exact ⟨Nat.not_lt_of_ge hs,Nat.not_lt_of_ge hd⟩

end TFIMCKG
