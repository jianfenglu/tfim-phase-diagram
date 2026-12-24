module

public import TFIMCKG.NewResults.Annulus.Outside

/-!
# The physical event on a torus chart

Appendix J.8, pp. 134–135, L5279–5283. The placement of the
active part of the elbow mask preserves the odd-walk event in both
directions. The same event can thus be tested before or after placement.
-/

public section
namespace TFIMCKG
open scoped Classical

variable (a b M : ℕ) [NeZero (a+b+a)] {w n : ℕ} [NeZero w] [NeZero n]
  (z : CylinderVertex w n) (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n)
  (ha : 1 ≤ a) {K g ρ : ℝ}

include hw hn ha

/-- An exact equivalence for every mask, irrespective of its mass.
To rule out extra odd walks in the image, extend any compatible
source coloring along the injective placement of vertices. -/
theorem elbowCircuit_iff_annular_walk (U : ElbowEdge a b M → Bool) :
    elbowCircuit a b M U ↔
      ∃ x : GraphFKVertex (CylinderVertex w n) M,
        x.1 ∈ centeredBox z (a+b+a) \ centeredBox z a ∧
        SignedWalk (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
          (spatialSeam (radialCut z)) (elbowTrace a b M z U) x x true := by
  let f := elbowVertex a b M z hw hn
  constructor
  · rw [elbowCircuit,exists_odd_walk_iff_cycle]
    rintro ⟨P,hle,hP,hq⟩
    have hp (i) (hi : P i = true) := Bool.and_eq_true_iff.mp (Bool.le_iff_imp.mp (hle i) hi)
    obtain ⟨x,hx,ht⟩ := exists_odd_annular_walk a b M z hw hn ha hP
      (fun i hi => Or.inl (of_decide_eq_true (hp i hi).2)) hq
    refine ⟨x,hx,ht.mono ((elbowTrace_le_iff a b M z).mpr fun i hi he => ?_)⟩
    exact (elbowTrace_eq_true a b M z).mpr ⟨i,hi,(hp i he).1,rfl⟩
  rintro ⟨x,_,hx⟩
  rw [elbowCircuit,← not_exists_fkTwistCompatible_iff_odd_walk]
  rintro ⟨c,hc⟩
  apply (not_exists_fkTwistCompatible_iff_odd_walk _ _ _ _).mpr ⟨x,hx⟩
  refine ⟨Function.extend f c (fun _ => false),?_⟩
  intro e he
  obtain ⟨i,hi,hu,rfl⟩ := (elbowTrace_eq_true a b M z).mp he
  obtain ⟨hp,hv⟩ := elbowEdge_endpoints a b M z hw hn i hi
  have h := hc i (Bool.and_eq_true_iff.mpr ⟨hu,decide_eq_true hi⟩)
  rw [← hp]
  rcases hv with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;>
    rw [hs,hd,f.injective.extend_apply,f.injective.extend_apply]
  · exact h
  rw [h,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

/-- A larger physical occupation containing the trace contains the
annular walk, even if exterior labels are removed. -/
theorem shellOdd_of_elbowCircuit {U : ElbowEdge a b M → Bool}
    {P : CylinderMeshEdge w n M → Bool} (h : elbowCircuit a b M U)
    (hu : elbowTrace a b M z U ≤ P) :
    shellOdd (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (Prod.fst ⁻¹' (centeredBox z (a+b+a) \ centeredBox z a)) (spatialSeam (radialCut z)) P := by
  obtain ⟨x,hx,ht⟩ := (elbowCircuit_iff_annular_walk a b M z hw hn ha U).mp h
  rw [shellOdd_iff_annular_walk]
  refine ⟨x,hx,ht.mono fun e => Bool.le_iff_imp.mpr fun he => ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.le_iff_imp.mp (hu e) he,
    decide_eq_true (elbowTrace_mem a b M z hw hn ha he)⟩

/-- The normalized free event tested on the physical image. -/
theorem elbowFreeProbability_eq_annular_walk (K g : ℝ) :
    elbowFreeProbability a b M K g =
      orderedFKWeightedEvent (fkFreeBondMarginal (elbowSrc a b M)
        (elbowDst a b M) (elbowCoupling a b M K g)) (fun U =>
          ∃ x : GraphFKVertex (CylinderVertex w n) M,
            x.1 ∈ centeredBox z (a+b+a) \ centeredBox z a ∧
            SignedWalk (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
              (spatialSeam (radialCut z)) (elbowTrace a b M z U) x x true) :=
  congrArg (orderedFKWeightedEvent _)
    (funext fun U => propext (elbowCircuit_iff_annular_walk a b M z hw hn ha U))

/-- Conditional law with the same physical event and no virtual wires. -/
theorem elbowFreeProbability_le_annular_exterior {G : Type} [Fintype G]
    (s d : ElbowEdge a b M ⊕ G → ElbowVertex a b M)
    (J : ElbowEdge a b M ⊕ G → ℝ) (hJ : 0 ≤ J)
    (hs : ∀ i, s (.inl i) = elbowSrc a b M i)
    (hd : ∀ i, d (.inl i) = elbowDst a b M i)
    (hc : ∀ i, J (.inl i) = elbowCoupling a b M K g i)
    (ω : G → Bool) (hω : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) ω) :
    elbowFreeProbability a b M K g ≤
      orderedFKWeightedEvent (fun U => fkBoundarySliceWeight s d J (U,ω)) (fun U =>
        ∃ x : GraphFKVertex (CylinderVertex w n) M,
          x.1 ∈ centeredBox z (a+b+a) \ centeredBox z a ∧
          SignedWalk (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
            (spatialSeam (radialCut z)) (elbowTrace a b M z U) x x true) :=
  (elbowFreeProbability_le_exterior a b M s d J hJ hs hd hc ω hω).trans_eq
    (congrArg (orderedFKWeightedEvent _)
      (funext fun U => propext (elbowCircuit_iff_annular_walk a b M z hw hn ha U)))

end TFIMCKG
