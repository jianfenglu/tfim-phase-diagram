module
public import TFIMCKG.OrderedAnnulusUniformTrial
public import TFIMCKG.OrderedAnnulusInwardBond

/-! Finite edge support of an annular path observable. The
normalizer remains that of the whole original square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedAnnulusLocalMask {j M : ℕ} (w : ℕ)
    (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (a : OrderedSquareMeshEdge j M → Bool) (e : OrderedSquareMeshEdge j M) : Bool :=
  orderedAnnulusMeshMask w a e &&
    decide (Z (graphFKSrc orderedRectBondSrc e).1 ∧ Z (graphFKDst orderedRectBondDst e).1)

theorem orderedAnnulusLocalMask_mono {j M : ℕ} (w : ℕ)
    (Z : OrderedRectSite (2*j) (2*j) → Prop) :
    Monotone (@orderedAnnulusLocalMask j M w Z) := by
  intro a b hab e
  have h := orderedAnnulusMeshMask_mono w hab e
  unfold orderedAnnulusLocalMask
  by_cases hh : Z (graphFKSrc orderedRectBondSrc e).1 ∧ Z (graphFKDst orderedRectBondDst e).1
  · simpa [hh] using h
  · simp [hh]

theorem orderedAnnulusLocalMask_of_fit {j M w : ℕ}
    (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (a : OrderedSquareMeshEdge j M → Bool) (e : OrderedSquareMeshEdge j M)
    (hs : orderedAnnulusInset j w ((graphFKSrc orderedRectBondSrc e).1.1.val,
      (graphFKSrc orderedRectBondSrc e).1.2.val))
    (hd : orderedAnnulusInset j w ((graphFKDst orderedRectBondDst e).1.1.val,
      (graphFKDst orderedRectBondDst e).1.2.val))
    (hZs : Z (graphFKSrc orderedRectBondSrc e).1)
    (hZd : Z (graphFKDst orderedRectBondDst e).1) :
    orderedAnnulusLocalMask w Z a e = a e := by
  simp [orderedAnnulusLocalMask,orderedAnnulusMeshMask_of_fit a e hs hd,hZs,hZd]

theorem orderedAnnulusFaceSite_translation {j M n h x y : ℕ}
    (q : ℕ) (hx : x+n ≤ 2*j) (hy : y+h ≤ 2*j) (u : OrderedAnnulusRectVertex n h M) :
    (orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
      (orderedRectTranslateMeshSites M hx hy u)).1 =
      orderedAnnulusFaceSite j q (x+u.1.1.val) (y+u.1.2.val) := by
  obtain ⟨⟨a,b⟩,t⟩ := u
  rw [orderedSquareQuarterIter_meshSites_time]
  unfold orderedAnnulusFaceSite
  change orderedIterateEmbedding (orderedSquareQuarterSites (2*j)).toEmbedding q
      (orderedRectTranslateMeshSites M hx hy ((a,b),t)).1 =
    orderedIterateEmbedding (orderedSquareQuarterSites (2*j)).toEmbedding q
      (Fin.ofNat (2*j+1) (x+a.val),Fin.ofNat (2*j+1) (y+b.val))
  apply congrArg (orderedIterateEmbedding (orderedSquareQuarterSites (2*j)).toEmbedding q)
  refine Prod.ext ?_ ?_ <;> apply Fin.ext
  · change x+a.val = (x+a.val)%(2*j+1)
    rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  · change y+b.val = (y+b.val)%(2*j+1)
    rw [Nat.mod_eq_of_lt (by have := b.isLt; omega)]

end TFIMCKG
