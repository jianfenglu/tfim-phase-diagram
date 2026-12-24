module

public import TFIMCKG.NewResults.Rods.Fiber
public import TFIMCKG.OrderedFreeMarkedCylinderMesh
public import TFIMCKG.CriticalFKImaginaryTime

/-! Two real-time observations at exact slots of an even periodic mesh. -/

@[expose] public noncomputable section
namespace TFIMCKG

def pairMeshSlot (n : ℕ) : Fin (2*n+1+1) := ⟨n+1, by omega⟩

theorem pairMeshSlot_time (n : ℕ) :
    orderedWorldlineStepTime (2*n+1) (pairMeshSlot n) = 1/2 := by
  simp only [orderedWorldlineStepTime, pairMeshSlot, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  field_simp
  ring

/-- With 2n+2 slots, the first argument of the observable is read at
the halfway point and its second argument at the initial slice. -/
def pairMeshMean (L : ℕ) (b : Boundary) (K g : ℝ) (n : ℕ)
    (f : SpinConfig (Site L) → SpinConfig (Site L) → ℝ) : ℝ :=
  disorderedIsingMean (graphFKSrc (spinSpatialSrc (L := L) (b := b)))
    (graphFKDst spinSpatialDst) (graphFKCoupling (2*n+1) (fun _ => K) g) (fun _ => 0)
    (fun a => f (fun x => a (x,pairMeshSlot n)) (fun x => a (x,0)))

end TFIMCKG
