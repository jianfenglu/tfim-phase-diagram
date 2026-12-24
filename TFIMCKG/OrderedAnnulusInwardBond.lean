module
public import TFIMCKG.OrderedAnnulusFirstLayer

/-! The actual inward crossing bond from a noncorner old-face
contact to its fresh layer-one column. The result identifies
spatial endpoints and preserves every physical circle time label. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedAnnulusBaseInwardBond (j x : ℕ) (hx : x < 2*j) : OrderedRectBond (2*j) (2*j) :=
  .inr (Fin.ofNat (2*j+1) x,⟨0,by omega⟩)

def orderedAnnulusInwardBond (j q x : ℕ) (hx : x < 2*j) : OrderedRectBond (2*j) (2*j) :=
  orderedIterateEmbedding (orderedSquareQuarterBonds (2*j)).toEmbedding q
    (orderedAnnulusBaseInwardBond j x hx)

theorem orderedSquareQuarterIter_meshBond_inl (L M q : ℕ) (e : OrderedRectBond L L) (t : Fin (M+1)) :
    orderedIterateEmbedding (orderedSquareQuarterMeshBonds L M).toEmbedding q (.inl (e,t)) =
      .inl (orderedIterateEmbedding (orderedSquareQuarterBonds L).toEmbedding q e,t) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (orderedSquareQuarterMeshBonds L M)
      (orderedIterateEmbedding (orderedSquareQuarterMeshBonds L M).toEmbedding q (.inl (e,t))) = _
    rw [ih]
    rfl

theorem orderedSquareQuarterIter_meshSites_time (L M q : ℕ) (a : OrderedRectSite L L) (t : Fin (M+1)) :
    orderedIterateEmbedding (orderedSquareQuarterMeshSites L M).toEmbedding q (a,t) =
      (orderedIterateEmbedding (orderedSquareQuarterSites L).toEmbedding q a,t) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (orderedSquareQuarterMeshSites L M)
      (orderedIterateEmbedding (orderedSquareQuarterMeshSites L M).toEmbedding q (a,t)) = _
    rw [ih]
    rfl

def orderedAnnulusFaceSite (j q x y : ℕ) : OrderedRectSite (2*j) (2*j) :=
  orderedIterateEmbedding (orderedSquareQuarterSites (2*j)).toEmbedding q
    (Fin.ofNat (2*j+1) x,Fin.ofNat (2*j+1) y)

theorem orderedAnnulusFaceSite_seam (j M q x y : ℕ) :
    (orderedAnnulusFaceSite j q x y,0) = orderedAnnulusSeamPoint j M q x y := by
  unfold orderedAnnulusSeamPoint orderedAnnulusSeamAnchor
  simp only [zero_mul,add_zero,orderedSquareQuarterIter_meshSites_time]
  rfl

theorem orderedAnnulusInwardBond_incidence (j q x : ℕ) (hx : x < 2*j) :
    let e := orderedAnnulusInwardBond j q x hx
    let o := orderedAnnulusFaceSite j q x 0
    let f := orderedAnnulusFaceSite j q x 1
    (orderedRectBondSrc e = o ∧ orderedRectBondDst e = f) ∨
      (orderedRectBondDst e = o ∧ orderedRectBondSrc e = f) := by
  let e₀ := orderedAnnulusBaseInwardBond j x hx
  have hBase₁ : orderedRectBondSrc e₀ = (Fin.ofNat (2*j+1) x,Fin.ofNat (2*j+1) 0) := rfl
  have hBase₂ : orderedRectBondDst e₀ = (Fin.ofNat (2*j+1) x,Fin.ofNat (2*j+1) 1) := by
    refine Prod.ext rfl ?_
    apply Fin.ext
    change 1 = 1 % (2*j+1)
    rw [Nat.mod_eq_of_lt (by omega)]
  obtain h|h := orderedSquareQuarterIter_incidence (2*j) 0 q (.inl (e₀,0))
  all_goals
    rw [orderedSquareQuarterIter_meshBond_inl] at h
    simp only [graphFKSrc,graphFKDst,orderedSquareQuarterIter_meshSites_time, hBase₁,hBase₂] at h
    have hs := congrArg Prod.fst h.1
    have hd := congrArg Prod.fst h.2
    first | exact Or.inl ⟨hs.symm,hd.symm⟩ | exact Or.inr ⟨hs.symm,hd.symm⟩

end TFIMCKG
