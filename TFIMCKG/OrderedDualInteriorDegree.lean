module
public import TFIMCKG.OrderedDualInteriorNeighbors
public import Mathlib.Algebra.BigOperators.Fin

/-! A bounded dual face has one neighbor for each active side.
Signed coordinates make the four active neighbor positions
distinct even when the north/south endpoint is a superface. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 800000

def orderedDualFaceNeighbor {W H : ℕ} (x : Fin W) (y : Fin H) (i : Fin 4) :
    OrderedDualRectVertex W H :=
  if i.val=0 then orderedDualSouth x y else
  if i.val=1 then orderedDualEast x y else
  if i.val=2 then orderedDualNorth x y else orderedDualWest x y

def orderedDualFaceSideCut (f : ℕ→ℕ→Bool) {W H : ℕ} (x : Fin W) (y : Fin H) (i : Fin 4) : Prop :=
  if i.val=0 then f x.val y.val≠f (x.val+1) y.val else
  if i.val=1 then f (x.val+1) y.val≠f (x.val+1) (y.val+1) else
  if i.val=2 then f x.val (y.val+1)≠f (x.val+1) (y.val+1) else
  f x.val y.val≠f x.val (y.val+1)

def orderedDualSideShift (i : Fin 4) : ℤ×ℤ :=
  if i.val=0 then (0,-1) else if i.val=1 then (1,0) else if i.val=2 then (0,1) else (-1,0)

def orderedDualLocalCoord {W H : ℕ} (x : Fin W) : OrderedDualRectVertex W H → ℤ×ℤ
  | .inl false => (x.val,-1)
  | .inl true => (x.val,H)
  | .inr (u,v) => (u.val,v.val)

theorem orderedDualSideShift_injective : Function.Injective orderedDualSideShift := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [orderedDualSideShift] at h ⊢

theorem orderedDual_face_neighbor_pos {W H : ℕ} (f : ℕ→ℕ→Bool)
    (x : Fin W) (y : Fin H) (i : Fin 4)
    (hLeft : ∀ j≤H,f 0 j=true) (hRight : ∀ j≤H,f W j=false)
    (hi : orderedDualFaceSideCut f x y i) :
    orderedDualLocalCoord x (orderedDualFaceNeighbor x y i)=
      ((x.val:ℤ)+(orderedDualSideShift i).1,(y.val:ℤ)+(orderedDualSideShift i).2) := by
  fin_cases i <;> simp [orderedDualFaceNeighbor,orderedDualFaceSideCut,orderedDualSideShift] at hi ⊢
  · unfold orderedDualSouth
    split <;> simp [orderedDualLocalCoord] <;> omega
  · unfold orderedDualEast
    split
    · simp [orderedDualLocalCoord]
    · have hx : x.val+1=W := by have := x.isLt; omega
      exact (hi (by rw [hx,hRight _ y.isLt.le,hRight _ y.isLt])).elim
  · unfold orderedDualNorth
    split <;> simp [orderedDualLocalCoord] <;> (have := y.isLt; omega)
  · unfold orderedDualWest
    split
    · simp [orderedDualLocalCoord]; omega
    · have hx : x.val=0 := by omega
      exact (hi (by rw [hx,hLeft _ y.isLt.le,hLeft _ y.isLt])).elim

theorem orderedDualFaceNeighbor_valid {W H : ℕ} (f : ℕ→ℕ→Bool)
    (x : Fin W) (y : Fin H) (hLeft : ∀ j≤H,f 0 j=true) (hRight : ∀ j≤H,f W j=false)
    (i : Fin 4) (hi : orderedDualFaceSideCut f x y i) :
    (orderedDualRectGraph W H f).Adj (.inr (x,y)) (orderedDualFaceNeighbor x y i) := by
  fin_cases i <;> simp [orderedDualFaceNeighbor,orderedDualFaceSideCut] at hi ⊢
  · exact orderedDualSouth_valid f x y hi
  · exact orderedDualEast_valid f x y hRight hi
  · exact orderedDualNorth_valid f x y hi
  · exact orderedDualWest_valid f x y hLeft hi

def orderedDualFaceNeighborEquiv {W H : ℕ} (f : ℕ→ℕ→Bool)
    (x : Fin W) (y : Fin H) (hLeft : ∀ j≤H,f 0 j=true) (hRight : ∀ j≤H,f W j=false) :
    {i : Fin 4 // orderedDualFaceSideCut f x y i} ≃
      (orderedDualRectGraph W H f).neighborSet (.inr (x,y)) := by
  let F (i : {i : Fin 4 // orderedDualFaceSideCut f x y i}) :
      (orderedDualRectGraph W H f).neighborSet (.inr (x,y)) :=
    ⟨orderedDualFaceNeighbor x y i.val,orderedDualFaceNeighbor_valid f x y hLeft hRight i.val i.property⟩
  apply Equiv.ofBijective F
  constructor
  · intro i j h
    have hN := congrArg (fun a : (orderedDualRectGraph W H f).neighborSet (.inr (x,y)) =>
      orderedDualLocalCoord x a.val) h
    change orderedDualLocalCoord x (orderedDualFaceNeighbor x y i.val) =
      orderedDualLocalCoord x (orderedDualFaceNeighbor x y j.val) at hN
    rw [orderedDual_face_neighbor_pos f x y i.val hLeft hRight i.property,
      orderedDual_face_neighbor_pos f x y j.val hLeft hRight j.property] at hN
    apply Subtype.ext
    apply orderedDualSideShift_injective
    exact Prod.ext (add_left_cancel (congrArg Prod.fst hN))
      (add_left_cancel (congrArg Prod.snd hN))
  · rintro ⟨v,hv⟩
    rcases orderedDualInterior_adj_cases f x y v hv with ⟨he,h⟩|⟨he,h⟩|⟨he,h⟩|⟨he,h⟩
    · refine ⟨⟨0,?_⟩,Subtype.ext ?_⟩
      · simpa [orderedDualFaceSideCut] using h
      · simpa [F,orderedDualFaceNeighbor] using he.symm
    · refine ⟨⟨1,?_⟩,Subtype.ext ?_⟩
      · simpa [orderedDualFaceSideCut] using h
      · simpa [F,orderedDualFaceNeighbor] using he.symm
    · refine ⟨⟨2,?_⟩,Subtype.ext ?_⟩
      · simpa [orderedDualFaceSideCut] using h
      · simpa [F,orderedDualFaceNeighbor] using he.symm
    · refine ⟨⟨3,?_⟩,Subtype.ext ?_⟩
      · simpa [orderedDualFaceSideCut] using h
      · simpa [F,orderedDualFaceNeighbor] using he.symm

theorem orderedDual_interior_degree_chart (W H : ℕ) (hH : 0<H) (f : ℕ→ℕ→Bool)
    (hLeft : ∀ j≤H,f 0 j=true) (hRight : ∀ j≤H,f W j=false) :
    OrderedDualRectDegreeChart W H f := by
  refine ⟨orderedDual_terminal_degree W H hH f false,orderedDual_terminal_degree W H hH f true,?_⟩
  intro x y
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← Fintype.card_congr (orderedDualFaceNeighborEquiv f x y hLeft hRight),
    Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_four]
  have h₀ : (0:Fin 4).val=0 := rfl
  have h₁ : (1:Fin 4).val=1 := rfl
  have h₂ : (2:Fin 4).val=2 := rfl
  have h₃ : (3:Fin 4).val=3 := rfl
  simp only [orderedDualFaceSideCut,orderedCutToggle,h₀,h₁,h₂,h₃,reduceCtorEq,ite_true,ite_false,ne_eq]
  set a := f x.val y.val
  set b := f (x.val+1) y.val
  set c := f (x.val+1) (y.val+1)
  set d := f x.val (y.val+1)
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end TFIMCKG
