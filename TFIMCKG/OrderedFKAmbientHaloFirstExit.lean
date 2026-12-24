module
public import TFIMCKG.OrderedFKCenteredHaloPathCollapse
public import TFIMCKG.OrderedBGWiredDyadicPhysicalRegistration
public import TFIMCKG.OrderedFKWindowPointColumn
public import TFIMCKG.OrderedFKAmbientConnectionGeometry

/-! First exits in nested centered boxes are the genuine retained
crossing bonds. At each dyadic resolution, all source-to-exterior and
wired pair queries factor through the *same* fixed permanent ghost
graph. In particular changing the outer observation box does not
change a hit of a *fixed* inner boundary. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Classical

def orderedFKAmbientHaloMeshBits (R n : ℕ) (C : OrderedFKAmbientDyadicCode) :
    GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) (orderedFKDyadicMeshSize n)→Bool :=
  orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n

def orderedFKAmbientHaloGhostBits (r n : ℕ) (C : OrderedFKAmbientDyadicCode) :
    OrderedCenteredHaloMeshKept r (orderedFKDyadicMeshSize n)→Bool
  | .inl (.inl (e,j))=>C (orderedHaloAmbientRetainedTag r (.inl (.inl e)),n,j.val)
  | .inl (.inr (x,j))=>C (orderedHaloAmbientRetainedTag r (.inr x),n,j.val)
  | .inr (e,j)=>C (orderedHaloAmbientRetainedTag r (.inl (.inr e)),n,j.val)

theorem orderedFKAmbientHaloMeshBits_retained {r R : ℕ} (h : r<R) (n : ℕ)
    (C : OrderedFKAmbientDyadicCode) :
    orderedFKAmbientHaloMeshBits R n C∘orderedCenteredHaloMeshEdgeClass h (orderedFKDyadicMeshSize n)∘Sum.inl =
      orderedFKAmbientHaloGhostBits r n C := by
  funext z
  rcases z with (⟨e,j⟩|⟨x,j⟩)|⟨e,j⟩
  · change C (orderedFKCenteredTag R (orderedCenteredHaloShellRetainedTag h (.inl (.inl e))),n,j.val)=_
    rw [orderedHaloAmbientRetainedTag_eq]; rfl
  · change C (orderedFKCenteredTag R (orderedCenteredHaloShellRetainedTag h (.inr x)),n,j.val)=_
    rw [orderedHaloAmbientRetainedTag_eq]; rfl
  · change C (orderedFKCenteredTag R (orderedCenteredHaloShellRetainedTag h (.inl (.inr e))),n,j.val)=_
    rw [orderedHaloAmbientRetainedTag_eq]; rfl

theorem orderedFKAmbientHaloMesh_hit_iff_fixedGhost {r R : ℕ} (h : r<R) (n : ℕ)
    (C : OrderedFKAmbientDyadicCode) (x : Site (2*r+1)) (t : ℝ) :
    orderedFKWindowPointColumnMesh orderedRectBondSrc orderedRectBondDst
      (orderedCenteredHaloPinned r R) (orderedCenteredDLRVertexEquiv h (.inl x)) t
      (orderedFKAmbientHaloMeshBits R n C) ↔
    fkIntrinsicConnected (ghostTrotterSrc orderedRectBondSrc (criticalExitInner r))
      (ghostTrotterDst (H:=CriticalSquareExit r) (V:=Site (2*r+1)) orderedRectBondDst)
      (orderedFKAmbientHaloGhostBits r n C)
      (.inl (x,halfOpenCircleCell (orderedFKDyadicMeshSize n) t)) (.inr ()) := by
  unfold orderedFKWindowPointColumnMesh
  have hh := orderedCenteredHaloMesh_hitOuter_iff_ghost h (orderedFKDyadicMeshSize n)
    (orderedFKAmbientHaloMeshBits R n C)
    (orderedCenteredDLRVertexEquiv h (.inl x),halfOpenCircleCell (orderedFKDyadicMeshSize n) t)
  rw [orderedFKAmbientHaloMeshBits_retained h n C,orderedCenteredHaloMeshProjection_inside] at hh
  exact hh

theorem orderedFKAmbientHaloMesh_wiredPair_iff_fixedGhost {r R : ℕ} (h : r<R) (n : ℕ)
    (C : OrderedFKAmbientDyadicCode) (x y : Site (2*r+1)) (t u : ℝ) :
    OrderedWiredConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedFKAmbientHaloMeshBits R n C) (orderedCenteredHaloMeshPins r R (orderedFKDyadicMeshSize n))
      (orderedCenteredDLRVertexEquiv h (.inl x),halfOpenCircleCell (orderedFKDyadicMeshSize n) t)
      (orderedCenteredDLRVertexEquiv h (.inl y),halfOpenCircleCell (orderedFKDyadicMeshSize n) u) ↔
    fkIntrinsicConnected (ghostTrotterSrc orderedRectBondSrc (criticalExitInner r))
      (ghostTrotterDst (H:=CriticalSquareExit r) (V:=Site (2*r+1)) orderedRectBondDst)
      (orderedFKAmbientHaloGhostBits r n C)
      (.inl (x,halfOpenCircleCell (orderedFKDyadicMeshSize n) t))
      (.inl (y,halfOpenCircleCell (orderedFKDyadicMeshSize n) u)) := by
  have hh := orderedCenteredHaloMesh_wiredConnected_iff h (orderedFKDyadicMeshSize n)
    (orderedFKAmbientHaloMeshBits R n C)
    (orderedCenteredDLRVertexEquiv h (.inl x),halfOpenCircleCell (orderedFKDyadicMeshSize n) t)
    (orderedCenteredDLRVertexEquiv h (.inl y),halfOpenCircleCell (orderedFKDyadicMeshSize n) u)
  dsimp only at hh
  rw [orderedFKAmbientHaloMeshBits_retained h n C,
    orderedCenteredHaloMeshProjection_inside,orderedCenteredHaloMeshProjection_inside] at hh
  exact hh

/-- Exact on the native ambient code, before exchanging any limits.
The target consists of all clock cells of all outer-boundary rods. -/
theorem orderedFKAmbientHaloPointColumn_event_eq {r R : ℕ} (h : r<R)
    (x : Site (2*r+1)) (t : ℝ) :
    orderedFKWindowPointColumnEvent orderedRectBondSrc orderedRectBondDst
      (orderedCenteredHaloPinned r R) (orderedCenteredDLRVertexEquiv h (.inl x)) t (orderedFKCenteredTag R) =
    orderedFKWindowPointColumnEvent orderedRectBondSrc orderedRectBondDst
      {v | criticalBoxBoundary (r+1) v} (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl x))
      t (orderedFKCenteredTag (r+1)) := by
  rw [←orderedFKAmbientWiredShell_pins r]
  ext C
  unfold orderedFKWindowPointColumnEvent
  simp only [Set.mem_ofPred_eq,orderedFKWindowPointColumnDyadic]
  constructor
  · intro hc
    exact hc.mono (fun n hn=>
      (orderedFKAmbientHaloMesh_hit_iff_fixedGhost (Nat.lt_succ_self r) n C x t).mpr
        ((orderedFKAmbientHaloMesh_hit_iff_fixedGhost h n C x t).mp hn))
  · intro hc
    exact hc.mono (fun n hn=>
      (orderedFKAmbientHaloMesh_hit_iff_fixedGhost h n C x t).mpr
        ((orderedFKAmbientHaloMesh_hit_iff_fixedGhost (Nat.lt_succ_self r) n C x t).mp hn))

theorem orderedFKAmbientHaloMesh_largeIntrinsic_le_smallWired {r R : ℕ} (h : r<R)
    (n : ℕ) (C : OrderedFKAmbientDyadicCode) (x y : Site (2*r+1)) (t u : ℝ)
    (hc : fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedFKAmbientHaloMeshBits R n C)
      (orderedCenteredDLRVertexEquiv h (.inl x),halfOpenCircleCell (orderedFKDyadicMeshSize n) t)
      (orderedCenteredDLRVertexEquiv h (.inl y),halfOpenCircleCell (orderedFKDyadicMeshSize n) u)) :
    let e := orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r)
    OrderedWiredConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedFKAmbientHaloMeshBits (r+1) n C)
      (orderedCenteredHaloMeshPins r (r+1) (orderedFKDyadicMeshSize n))
      (e (.inl x),halfOpenCircleCell (orderedFKDyadicMeshSize n) t)
      (e (.inl y),halfOpenCircleCell (orderedFKDyadicMeshSize n) u) := by
  exact (orderedFKAmbientHaloMesh_wiredPair_iff_fixedGhost (Nat.lt_succ_self r) n C x y t u).mpr
    ((orderedFKAmbientHaloMesh_wiredPair_iff_fixedGhost h n C x y t u).mp (.inl hc))

end TFIMCKG
