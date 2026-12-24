module

public import TFIMCKG.NewResults.Annulus.Trace

/-!
# Odd radial walks in larger hosts

Appendix J.8, pp. 134–135, L5279–5283. Test an arbitrary host by
restricting its actual occupied bonds to the annulus. An elbow walk
survives enlargement without using exterior bonds or identifications.
For an isolated elbow we can always choose a sufficiently large chart.
-/

public section
namespace TFIMCKG
open scoped Classical

section Host
variable (M : ℕ) {w n : ℕ} (z : CylinderVertex w n)

/-- The shell event uses only the physical labels in `ringEdges`.
The initial site of the witness also belongs to the annulus. -/
theorem shellOdd_iff_annular_walk (r s : ℕ) (U : CylinderMeshEdge w n M → Bool) :
    shellOdd (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (Prod.fst ⁻¹' (centeredBox z s \ centeredBox z r)) (spatialSeam (radialCut z)) U ↔
    ∃ x : GraphFKVertex (CylinderVertex w n) M, x.1 ∈ centeredBox z s \ centeredBox z r ∧
      SignedWalk (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (spatialSeam (radialCut z)) (fun e => U e && decide (e ∈ ringEdges M z r s)) x x true := by
  have hm : orderedAnnulusRegionMask (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (Prod.fst ⁻¹' (centeredBox z s \ centeredBox z r)) U =
      (fun e => U e && decide (e ∈ ringEdges M z r s)) := by
    funext e
    exact congrArg (fun b => U e && b) (decide_eq_decide.mpr Iff.rfl)
  rw [shellOdd_iff_odd_walk,hm]
  refine ⟨fun ⟨x,hx⟩ => ⟨x,?_,hx⟩,fun ⟨x,_,hx⟩ => ⟨x,hx⟩⟩
  have h := hx.endpoints (R := fun v => v.1 ∈ centeredBox z s \ centeredBox z r)
    (fun e he => (show e ∈ ringEdges M z r s from of_decide_eq_true (Bool.and_eq_true_iff.mp he).2))
  exact (h.resolve_left fun he => Bool.false_ne_true he.2.symm).1

end Host

section Placement
variable (a b M : ℕ) {w n : ℕ} [NeZero w] [NeZero n] (z : CylinderVertex w n)
  [NeZero (a+b+a)] {P : ElbowEdge a b M → Bool} {U : CylinderMeshEdge w n M → Bool}
  (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n)

include hw hn in
/-- It suffices to preserve the occupied active labels. The host need
not itself be a parity graph. -/
theorem shellOdd_of_odd_elbow (ha : 1 ≤ a)
    (hP : binaryIncidence (elbowSrc a b M) (elbowDst a b M) (binaryBit ∘ P) = 0)
    (hs : ∀ i, P i = true → elbowWithTime a b M i)
    {j : Fin 4} (ho : seamCharge P (FourTiles.swap j) ≠ 0)
    (hu : elbowTrace a b M z P ≤ U) :
    shellOdd (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (Prod.fst ⁻¹' (centeredBox z (a+b+a) \ centeredBox z a)) (spatialSeam (radialCut z)) U := by
  obtain ⟨x,hx,h⟩ := exists_odd_annular_walk a b M z hw hn ha hP hs ho
  rw [shellOdd_iff_annular_walk]
  refine ⟨x,hx,h.mono fun e => Bool.le_iff_imp.mpr fun he => ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.le_iff_imp.mp (hu e) he,
    decide_eq_true (elbowTrace_mem a b M z hw hn ha he)⟩

include hw hn in
/-- Direct specialization to any nonzero atom of the elbow parity law. -/
theorem shellOdd_of_elbow_cycleMass (ha : 1 ≤ a) {K g : ℝ}
    (hP : cycleMass (elbowSrc a b M) (elbowDst a b M) (elbowCoupling a b M K g) P ≠ 0)
    {j : Fin 4} (ho : seamCharge P (FourTiles.swap j) ≠ 0)
    (hu : ∀ i, elbowActive a b M i → P i = true → U (elbowEdge a b M z i) = true) :
    shellOdd (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (Prod.fst ⁻¹' (centeredBox z (a+b+a) \ centeredBox z a)) (spatialSeam (radialCut z)) U := by
  obtain ⟨hc,hs⟩ := elbow_cycle_support a b M hP
  exact shellOdd_of_odd_elbow a b M z hw hn ha hc hs ho ((elbowTrace_le_iff a b M z).mpr hu)

end Placement

/-- For a free ring of any positive aspect, including the square case,
choose a chart large enough to realize the physical walk. The two radii
are exactly those of J.8.1. -/
theorem exists_odd_annular_walk_at_aspect (T b M : ℕ) [NeZero (T*b+b+T*b)]
    (hT : 1 ≤ T) (hb : 1 ≤ b) {P : ElbowEdge (T*b) b M → Bool}
    (hP : binaryIncidence (elbowSrc (T*b) b M) (elbowDst (T*b) b M) (binaryBit ∘ P) = 0)
    (hs : ∀ i, P i = true → elbowWithTime (T*b) b M i)
    {j : Fin 4} (ho : seamCharge P (FourTiles.swap j) ≠ 0) :
    let L := 4*(T*b+b+T*b)+4
    ∀ z : CylinderVertex L L, ∃ x : GraphFKVertex (CylinderVertex L L) M,
      x.1 ∈ centeredBox z ((2*T+1)*b) \ centeredBox z (T*b) ∧
      SignedWalk (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (spatialSeam (radialCut z)) (elbowTrace (T*b) b M z P) x x true := by
  intro L z
  rw [show (2*T+1)*b = T*b+b+T*b by ring]
  exact exists_odd_annular_walk (T*b) b M z le_rfl le_rfl (Nat.mul_pos hT hb) hP hs ho

end TFIMCKG
