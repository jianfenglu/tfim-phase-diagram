module

public import TFIMCKG.NewResults.Annulus.Odd

/-!
# The occupied elbow graph in the square annulus

Appendix J.8.1, pp. 134–135, L5279–5283. The trace is the image
of the occupied active labels alone. It retains the full time
coordinates of every step. The radial cut crosses precisely the
occupied bonds of joint three in this image.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable (a b M : ℕ) {w n : ℕ} [NeZero w] [NeZero n] (z : CylinderVertex w n)

/-- Occupied torus labels contributed by the four plus tiles and their joints. -/
def elbowTrace (P : ElbowEdge a b M → Bool) (e : CylinderMeshEdge w n M) : Bool :=
  decide (∃ i, elbowActive a b M i ∧ P i = true ∧ elbowEdge a b M z i = e)

variable {P : ElbowEdge a b M → Bool} {e : CylinderMeshEdge w n M}

theorem elbowTrace_eq_true :
    elbowTrace a b M z P e = true ↔
      ∃ i, elbowActive a b M i ∧ P i = true ∧ elbowEdge a b M z i = e :=
  decide_eq_true_iff

/-- A host contains the trace exactly when it keeps each occupied active edge. -/
theorem elbowTrace_le_iff {U : CylinderMeshEdge w n M → Bool} :
    elbowTrace a b M z P ≤ U ↔
      ∀ i, elbowActive a b M i → P i = true → U (elbowEdge a b M z i) = true := by
  constructor
  · intro h i hi hp
    exact Bool.le_iff_imp.mp (h _) ((elbowTrace_eq_true a b M z).mpr ⟨i,hi,hp,rfl⟩)
  intro h e
  refine Bool.le_iff_imp.mpr fun he => ?_
  obtain ⟨i,hi,hp,rfl⟩ := (elbowTrace_eq_true a b M z).mp he
  exact h i hi hp

variable [NeZero (a+b+a)] (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n)

include hw hn in
theorem elbowTrace_apply (P : ElbowEdge a b M → Bool) (i : ElbowEdge a b M)
    (hi : elbowActive a b M i) :
    elbowTrace a b M z P (elbowEdge a b M z i) = P i := by
  rw [Bool.eq_iff_iff,elbowTrace_eq_true]
  constructor
  · rintro ⟨k,hk,hp,he⟩
    exact (elbowEdge_injOn a b M z hw hn hk hi he) ▸ hp
  exact fun hp => ⟨i,hi,hp,rfl⟩

include hw hn in
theorem elbowTrace_mem (ha : 1 ≤ a) (he : elbowTrace a b M z P e = true) :
    e ∈ ringEdges M z a (a+b+a) := by
  obtain ⟨i,hi,_,rfl⟩ := (elbowTrace_eq_true a b M z).mp he
  exact elbowEdge_mem a b M z ha hw hn i hi

include hw hn in
/-- The positive horizontal dual ray sees exactly the occupied seam labels.
No temporal edge can contribute. -/
theorem elbowTrace_radial_iff :
    (elbowTrace a b M z P e = true ∧ spatialSeam (radialCut z) e = true) ↔
      ∃ u : Fin b × Fin (M+1), P (.inr (3,u)) = true ∧
        elbowEdge a b M z (.inr (3,u)) = e := by
  constructor
  · rintro ⟨he,hp⟩
    obtain ⟨i,hi,hq,rfl⟩ := (elbowTrace_eq_true a b M z).mp he
    rw [← (elbowEdge_endpoints a b M z hw hn i hi).1] at hp
    rcases i with ⟨j,f⟩ | ⟨j,u⟩
    · exact (Bool.false_ne_true hp).elim
    have hj : j = 3 := of_decide_eq_true hp
    subst j
    exact ⟨u,hq,rfl⟩
  rintro ⟨u,hp,rfl⟩
  refine ⟨(elbowTrace_eq_true a b M z).mpr ⟨.inr (3,u),trivial,hp,rfl⟩,?_⟩
  rw [← (elbowEdge_endpoints a b M z hw hn (.inr (3,u)) trivial).1]
  rfl

include hw hn in
/-- An odd joint in an even elbow graph yields a closed timed walk
with odd radial winding, entirely on the occupied physical image. -/
theorem exists_odd_annular_walk (ha : 1 ≤ a)
    (hP : binaryIncidence (elbowSrc a b M) (elbowDst a b M) (binaryBit ∘ P) = 0)
    (hs : ∀ i, P i = true → elbowWithTime a b M i)
    {j : Fin 4} (ho : seamCharge P (FourTiles.swap j) ≠ 0) :
    ∃ x : GraphFKVertex (CylinderVertex w n) M,
      x.1 ∈ centeredBox z (a+b+a) \ centeredBox z a ∧
      SignedWalk (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (spatialSeam (radialCut z)) (elbowTrace a b M z P) x x true := by
  obtain ⟨x,hx⟩ := exists_odd_elbow_walk a b M hP hs ho
  let f := elbowVertex a b M z hw hn
  have ht : SignedWalk (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (spatialSeam (radialCut z)) (elbowTrace a b M z P) (f x) (f x) true := by
    refine hx.map f (elbowEdge a b M z) fun i hi => ?_
    obtain ⟨hp,hi⟩ := Bool.and_eq_true_iff.mp hi
    have hai := of_decide_eq_true hi
    exact ⟨(elbowTrace_eq_true a b M z).mpr ⟨i,hai,hp,rfl⟩,
      elbowEdge_endpoints a b M z hw hn i hai⟩
  have hm := ht.endpoints (R := fun v => v.1 ∈ centeredBox z (a+b+a) \ centeredBox z a)
    (fun _ he => elbowTrace_mem a b M z hw hn ha he)
  exact ⟨f x,(hm.resolve_left fun h => Bool.false_ne_true h.2.symm).1,ht⟩

end TFIMCKG
