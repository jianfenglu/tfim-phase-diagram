module

public import TFIMCKG.NewResults.Reflection.Levels

/-!
# Synchronized pairs of walks

Appendix J.3.2, L4996–5001. On the product of the two projections,
allow either walker to move horizontally and require vertical moves
to be simultaneous. Label a pair by reachability from the initial
fiber. The vertical flux of the label is constant along the first
walk and nonzero at the start. This replaces the passage to a generic
level of a continuous difference map.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open SpatialGrid
open scoped Classical

variable {w h M : ℕ} {P Q : CylinderShape w h M}

inductive SyncWalk (P Q : CylinderShape w h M) :
    CylinderVertex w h → CylinderVertex w h → CylinderVertex w h → CylinderVertex w h → Prop
  | stay {x u} (hx : visitsRod x P) (hu : visitsRod u Q) (he : x.2 = u.2) :
    SyncWalk P Q x u x u
  | left {x u} (hx : usesRowBond P x) (hu : visitsRod u Q) (he : x.2 = u.2) :
    SyncWalk P Q x u ((rectangle w h).X x) u
  | right {x u} (hx : visitsRod x P) (hu : usesRowBond Q u) (he : x.2 = u.2) :
    SyncWalk P Q x u x ((rectangle w h).X u)
  | up {x u} (hx : usesColumnBond P x) (hu : usesColumnBond Q u) (he : x.2 = u.2) :
    SyncWalk P Q x u ((rectangle w h).Y x) ((rectangle w h).Y u)
  | rev {x u y v} (p : SyncWalk P Q x u y v) : SyncWalk P Q y v x u
  | append {x u y v z t} (p : SyncWalk P Q x u y v) (q : SyncWalk P Q y v z t) :
    SyncWalk P Q x u z t

variable {x u y v : CylinderVertex w h}

def matchedLevel (P Q : CylinderShape w h M) (x u : CylinderVertex w h) : Prop :=
  visitsRod x P ∧ visitsRod u Q ∧ x.2 = u.2

theorem SyncWalk.levels (p : SyncWalk P Q x u y v) :
    matchedLevel P Q x u ∧ matchedLevel P Q y v := by
  induction p with
  | stay hx hu he => exact ⟨⟨hx,hu,he⟩,hx,hu,he⟩
  | left hx hu he => exact ⟨⟨hx.visits.1,hu,he⟩,hx.visits.2,hu,he⟩
  | right hx hu he => exact ⟨⟨hx,hu.visits.1,he⟩,hx,hu.visits.2,he⟩
  | up hx hu he =>
    exact ⟨⟨hx.visits.1,hu.visits.1,he⟩,hx.visits.2,hu.visits.2,congrArg (finRotate h) he⟩
  | rev _ ih => exact ih.symm
  | append _ _ ih ij => exact ⟨ih.1,ij.2⟩

def syncLabel (P Q : CylinderShape w h M) (o x u : CylinderVertex w h) : ZMod 2 :=
  if ∃ r, SyncWalk P Q o r x u then 1 else 0

theorem SyncWalk.syncLabel_eq (p : SyncWalk P Q x u y v) (o : CylinderVertex w h) :
    syncLabel P Q o x u = syncLabel P Q o y v := by
  have he : (∃ r, SyncWalk P Q o r x u) ↔ ∃ r, SyncWalk P Q o r y v := by
    exact ⟨fun ⟨r,hr⟩ => ⟨r,hr.append p⟩,fun ⟨r,hr⟩ => ⟨r,hr.append p.rev⟩⟩
  simp only [syncLabel,he]

theorem TraceWalk.syncFlux {a b : ℤ} (p : TraceWalk P x y a b)
    (hQ : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (binaryBit ∘ Q) = 0) (o : CylinderVertex w h) :
    levelFlux Q x.2 (syncLabel P Q o x) = levelFlux Q y.2 (syncLabel P Q o y) := by
  induction p with
  | east x hx =>
    exact levelFlux_congr _ (fun _ he hu =>
      (SyncWalk.left hx hu.visits.1 he.symm).syncLabel_eq o)
  | north x hx =>
    exact levelFlux_rotate hQ _
      (fun _ he hu => (SyncWalk.right hx.visits.2 hu he.symm).syncLabel_eq o)
      (fun _ he hu => (SyncWalk.up hx hu he.symm).syncLabel_eq o)
  | nil => rfl
  | rev _ ih => exact ih.symm
  | append _ _ ih ij => exact ih.trans ij

theorem TraceWalk.synchronize [NeZero w] [NeZero h] {a b : ℤ}
    (p : TraceWalk P x y a b) (hx : visitsRod x P)
    (hQ : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (binaryBit ∘ Q) = 0)
    (hq : seamCharge Q (transverseSwap w h M) ≠ 0) :
    ∃ u v, SyncWalk P Q x u y v := by
  by_contra! hn
  apply hq
  rw [← levelFlux_one hQ x.2]
  refine Eq.trans ?_ ((p.syncFlux hQ x).trans ?_)
  · refine levelFlux_congr _ fun u he hu => ?_
    exact (ite_eq_left (show ∃ r, SyncWalk P Q x r x u from
      ⟨u,.stay hx hu.visits.1 he.symm⟩)).symm
  · exact Finset.sum_eq_zero fun v _ => by simp [syncLabel,hn]

end TFIMCKG
