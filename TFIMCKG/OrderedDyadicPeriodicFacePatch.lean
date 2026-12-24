module
public import TFIMCKG.OrderedFKTorusRegisteredSlice
public import TFIMCKG.OrderedRectSquarePhysicalBonds
public import TFIMCKG.OrderedDyadicOutgoingFace

/-! Literal translated outgoing rectangle at the center of a
registered periodic spatial square. Every local spatial and seam
edge is one actual ambient edge, with its original coupling. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

abbrev OrderedDyadicRefVertex (A s M : ℕ) :=
  GraphFKVertex (OrderedRectSite (orderedDyadicFaceWidth A s) (orderedDyadicFaceDepth A s)) M

abbrev OrderedDyadicRefEdge (A s M : ℕ) :=
  GraphFKEdge (OrderedRectSite (orderedDyadicFaceWidth A s) (orderedDyadicFaceDepth A s))
    (OrderedRectBond (orderedDyadicFaceWidth A s) (orderedDyadicFaceDepth A s)) M

def orderedDyadicFaceToSquareV (A s M : ℕ) :
    OrderedDyadicRefVertex A s M ↪ FKTrotterVertex (2*orderedDyadicFaceDepth A s+1) M :=
  orderedRectTranslateMeshSites (x₀:=0) (y₀:=orderedDyadicFaceDepth A s) M
    (by rw [Nat.zero_add]) (by omega)

def orderedDyadicFaceToSquareE (A s M : ℕ) :
    OrderedDyadicRefEdge A s M ↪ FKTrotterEdge (2*orderedDyadicFaceDepth A s+1) M .free :=
  (orderedRectTranslateMeshBonds (x₀:=0) (y₀:=orderedDyadicFaceDepth A s) M
    (by rw [Nat.zero_add]) (by omega)).trans (orderedRectSquareMeshEquiv _ M).toEmbedding

def orderedDyadicPeriodicV {L : ℕ} [NeZero L] (A s M : ℕ)
    (h : 2*orderedDyadicFaceDepth A s+3≤L) (x : Site L) :
    OrderedDyadicRefVertex A s M ↪ FKTrotterVertex L M :=
  (orderedDyadicFaceToSquareV A s M).trans
    (orderedTorusCompareVertex h M (orderedTorusCenterOffset h x))

def orderedDyadicPeriodicE {L : ℕ} [NeZero L] (A s M : ℕ)
    (h : 2*orderedDyadicFaceDepth A s+3≤L) (x : Site L) :
    OrderedDyadicRefEdge A s M ↪ FKTrotterEdge L M .periodic :=
  (orderedDyadicFaceToSquareE A s M).trans
    (orderedTorusCompareEdge h M (orderedTorusCenterOffset h x))

theorem orderedDyadicFaceToSquare_incidence (A s M : ℕ) :
    OrderedFKSameUndirected (orderedDyadicFaceToSquareV A s M∘graphFKSrc orderedRectBondSrc)
      (orderedDyadicFaceToSquareV A s M∘graphFKDst orderedRectBondDst)
      (fkTrotterSrc∘orderedDyadicFaceToSquareE A s M) (fkTrotterDst∘orderedDyadicFaceToSquareE A s M) := by
  intro e
  let H := orderedDyadicFaceDepth A s
  have hx : 0+orderedDyadicFaceWidth A s≤2*H := by
    change 0+orderedDyadicFaceWidth A s≤2*orderedDyadicFaceDepth A s
    rw [Nat.zero_add]
  have hy : H+H≤2*H := by omega
  let j := orderedRectTranslateMeshBonds (x₀:=0) (y₀:=H) M hx hy
  have ht := orderedRectTranslateMesh_incidence (x₀:=0) (y₀:=H) M hx hy e
  have hi := orderedRectSquareMesh_incidence (2*H) M (j e)
  rcases hi with ⟨hs,hd⟩|⟨hs,hd⟩
  · exact Or.inl ⟨ht.1.trans hs,ht.2.trans hd⟩
  · exact Or.inr ⟨ht.1.trans hs,ht.2.trans hd⟩

theorem orderedDyadicPeriodic_incidence {L : ℕ} [NeZero L] (A s M : ℕ)
    (h : 2*orderedDyadicFaceDepth A s+3≤L) (x : Site L) :
    OrderedFKSameUndirected (orderedDyadicPeriodicV A s M h x∘graphFKSrc orderedRectBondSrc)
      (orderedDyadicPeriodicV A s M h x∘graphFKDst orderedRectBondDst)
      (fkTrotterSrc∘orderedDyadicPeriodicE A s M h x) (fkTrotterDst∘orderedDyadicPeriodicE A s M h x) := by
  intro a
  let v := orderedTorusCompareVertex h M (orderedTorusCenterOffset h x)
  have h₀ := orderedDyadicFaceToSquare_incidence A s M a
  have h₁ := orderedTorusCompare_incidence h M (orderedTorusCenterOffset h x)
    (orderedDyadicFaceToSquareE A s M a)
  rcases h₀ with ⟨hs,hd⟩|⟨hs,hd⟩ <;> rcases h₁ with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact Or.inl ⟨(congrArg v hs).trans hu,(congrArg v hd).trans hv⟩
  · exact Or.inr ⟨(congrArg v hs).trans hu,(congrArg v hd).trans hv⟩
  · exact Or.inr ⟨(congrArg v hs).trans hv,(congrArg v hd).trans hu⟩
  · exact Or.inl ⟨(congrArg v hs).trans hv,(congrArg v hd).trans hu⟩

theorem orderedDyadicPeriodic_coupling {L : ℕ} [NeZero L] (A s M : ℕ)
    (h : 2*orderedDyadicFaceDepth A s+3≤L) (x : Site L) (K g : ℝ)
    (a : OrderedDyadicRefEdge A s M) :
    fkTrotterCoupling K g (orderedDyadicPeriodicE A s M h x a)=graphFKCoupling M (fun _=>K) g a := by
  rcases a with a|a <;> rfl

end TFIMCKG
