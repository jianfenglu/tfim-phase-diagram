module
public import TFIMCKG.OrderedAnnulusLocalFirstLayer
public import TFIMCKG.OrderedAnnulusPhysicalMask

/-! Finite unreadness certificate for local contact events. Incoming
bridge windows are retained, but only when both endpoints are in the
same proved spatial footprint as the middle annular route. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedAnnulusLocalEdges {j M : ℕ}
    (Z : OrderedRectSite (2*j) (2*j) → Prop) : Finset (OrderedSquareMeshEdge j M) :=
  Finset.univ.filter fun e => Z (graphFKSrc orderedRectBondSrc e).1 ∧ Z (graphFKDst orderedRectBondDst e).1

theorem orderedAnnulusLocalEdges_mem {j M : ℕ} (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (e : OrderedSquareMeshEdge j M) :
    e ∈ orderedAnnulusLocalEdges Z ↔
      Z (graphFKSrc orderedRectBondSrc e).1 ∧ Z (graphFKDst orderedRectBondDst e).1 := by
  simp [orderedAnnulusLocalEdges]

def orderedAnnulusLocalContactMask {j M : ℕ} (w : ℕ) (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (add : Finset (OrderedSquareMeshEdge j M))
    (a : OrderedSquareMeshEdge j M → Bool) (e : OrderedSquareMeshEdge j M) : Bool :=
  orderedAnnulusLocalMask w Z a e || (a e && decide (e ∈ add))

theorem orderedAnnulusLocalContactMask_mono {j M : ℕ} (w : ℕ) (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (A : Finset (OrderedSquareMeshEdge j M)) :
    Monotone (orderedAnnulusLocalContactMask w Z A) := by
  intro a a' ha e
  have h := orderedAnnulusLocalMask_mono w Z ha e
  have he := ha e
  unfold orderedAnnulusLocalContactMask
  cases h₁ : orderedAnnulusLocalMask w Z a e <;> cases h₂ : orderedAnnulusLocalMask w Z a' e <;>
    cases h₃ : a e <;> cases h₄ : a' e <;> cases hd : decide (e ∈ A) <;> simp_all

theorem orderedAnnulusLocalContactMask_ge {j M : ℕ}
    (w : ℕ) (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (add : Finset (OrderedSquareMeshEdge j M)) (a : OrderedSquareMeshEdge j M → Bool) :
    orderedAnnulusLocalMask w Z a ≤ orderedAnnulusLocalContactMask w Z add a := by
  intro e
  unfold orderedAnnulusLocalContactMask
  cases orderedAnnulusLocalMask w Z a e <;> simp

theorem orderedAnnulusLocalContactMask_preserves {j M : ℕ}
    (w : ℕ) (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (add : Finset (OrderedSquareMeshEdge j M)) (a : OrderedSquareMeshEdge j M → Bool)
    (e : OrderedSquareMeshEdge j M) (h : e ∈ add) (ha : a e = true) :
    orderedAnnulusLocalContactMask w Z add a e = true := by
  simp [orderedAnnulusLocalContactMask,h,ha]

theorem orderedAnnulusLocalContactMask_preserves_rod {j M w q x : ℕ}
    (hx₀ : 0 < x) (hx₁ : x < 2*j) (hw₀ : 1 < w) (hw : w ≤ j)
    (Z : OrderedRectSite (2*j) (2*j) → Prop) (hZ : Z (orderedAnnulusFaceSite j q x 1))
    (add : Finset (OrderedSquareMeshEdge j M)) (a : OrderedSquareMeshEdge j M → Bool)
    (t : Fin (M+1)) (ha : a (.inr (orderedAnnulusFaceSite j q x 1,t)) = true) :
    orderedAnnulusLocalContactMask w Z add a (.inr (orderedAnnulusFaceSite j q x 1,t)) = true := by
  let u := orderedAnnulusFaceSite j q x 1
  have h := orderedAnnulusFreshColumn_fit (j:=j) (M:=M) (w:=w) (q:=q) hx₀ hx₁ hw₀ hw
  have hF := orderedAnnulusLocalMask_of_fit (j:=j) (M:=M) (w:=w) Z a
    (.inr (u,t)) (by exact h) (by exact h) (by exact hZ) (by exact hZ)
  unfold orderedAnnulusLocalContactMask
  rw [hF]
  simp [u,ha]

theorem orderedAnnulusLocalContactMask_false_outside {j M : ℕ}
    (w : ℕ) (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (add : Finset (OrderedSquareMeshEdge j M)) (hA : add ⊆ orderedAnnulusLocalEdges Z)
    (a : OrderedSquareMeshEdge j M → Bool) (e : OrderedSquareMeshEdge j M) (he : e ∉ orderedAnnulusLocalEdges Z) :
    orderedAnnulusLocalContactMask w Z add a e = false := by
  have he' := mt (orderedAnnulusLocalEdges_mem Z e).mpr he
  have h' : e ∉ add := fun hh => he (hA hh)
  simp [orderedAnnulusLocalContactMask,orderedAnnulusLocalMask,he',h']

local instance (priority := high) orderedAnnulusLocalContactDecEq (j M : ℕ) :
    DecidableEq (OrderedSquareMeshEdge j M) := Classical.decEq _

theorem orderedAnnulusLocalContact_hasSupport {j M : ℕ}
    (w : ℕ) (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (add : Finset (OrderedSquareMeshEdge j M)) (hA : add ⊆ orderedAnnulusLocalEdges Z)
    (U V : OrderedSquareMeshVertex j M → Prop) :
    orderedFKEventSupport (orderedAnnulusLocalEdges Z) (fun a => ∃ x y, U x ∧ V y ∧
      fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusLocalContactMask w Z add a) x y) := by
  intro e he a c
  have h : orderedAnnulusLocalContactMask w Z add (Function.update a e c) =
      orderedAnnulusLocalContactMask w Z add a := by
    funext f
    by_cases hh : f=e
    · subst f
      rw [orderedAnnulusLocalContactMask_false_outside w Z add hA _ _ he,
        orderedAnnulusLocalContactMask_false_outside w Z add hA _ _ he]
    · unfold orderedAnnulusLocalContactMask orderedAnnulusLocalMask orderedAnnulusMeshMask
      rw [Function.update_of_ne hh]
  change (∃ x y, U x ∧ V y ∧
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedAnnulusLocalContactMask w Z add (Function.update a e c)) x y) ↔
    (∃ x y, U x ∧ V y ∧
      fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusLocalContactMask w Z add a) x y)
  rw [h]

end TFIMCKG
