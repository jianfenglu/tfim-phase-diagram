module

public import TFIMCKG.NewResults.Reflection.Action
import TFIMCKG.NewResults.Reflection.Invariance

/-!
# Width isometries before fair thinning

Appendix J.3.1, p. 122, L4961–4964. Moving all the edges of a parity
graph transports each full charged component. Reindexing the signed sum
of J.2.1 then preserves each skeleton weight, even for an empty family.

The component and skeleton arguments are adapted from the independent
IsometryReview probe in `docs/audits/proofs/IsometryReview/Probe.lean.txt`,
lines 200–256 and 375–404.
-/

public section
namespace TFIMCKG
open scoped Classical

variable {w h M : ℕ} [NeZero w] (z : Bool × Fin w)

private theorem oddPart_shiftShape_of_eq (P : CylinderShape w h M)
    (u v : GraphFKVertex (CylinderVertex w h) M)
    (huv : oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u =
      oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P v) :
    oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (shiftShape z h M P)
      (shiftMeshVertex z h M u) =
      oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (shiftShape z h M P)
        (shiftMeshVertex z h M v) := by
  have hc : fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u v :=
    Quotient.exact huv
  clear huv
  induction hc with
  | rel u v huv =>
    obtain ⟨e, he, rfl, rfl⟩ := huv
    have hp := oddPart_edge (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (shiftShape z h M P)
      ((shiftShape_shiftMeshEdge z P e).trans he)
    rcases shiftMeshEdge_endpoints z e with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rwa [hs, hd] at hp
    · rw [hs, hd] at hp
      exact hp.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

/-- The isometry preserves the partition into components in both directions. -/
theorem oddPart_shiftShape_eq_iff (P : CylinderShape w h M)
    (u v : GraphFKVertex (CylinderVertex w h) M) :
    oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (shiftShape z h M P)
      (shiftMeshVertex z h M u) =
      oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (shiftShape z h M P)
        (shiftMeshVertex z h M v) ↔
      oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u =
      oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P v := by
  refine ⟨fun he => ?_, oddPart_shiftShape_of_eq z P u v⟩
  rcases u with ⟨x, t⟩
  rcases v with ⟨y, r⟩
  have hi := oddPart_shiftShape_of_eq (inverseShift z) _ _ _ he
  rw [shiftShape_inverseShift_shiftShape] at hi
  simpa only [shiftMeshVertex_apply, shiftRod_inverseShift_shiftRod] using hi

/-- If reflection reverses an occupied edge, either endpoint selects the same component. -/
theorem rootEdges_shiftShape (P : CylinderShape w h M) (v : GraphFKVertex (CylinderVertex w h) M) :
    rootEdges (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (shiftShape z h M P)
        (shiftMeshVertex z h M v) =
      shiftShape z h M (rootEdges (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P v) := by
  funext f
  obtain ⟨e, rfl⟩ := (shiftMeshEdge z h M).surjective f
  rw [shiftShape_shiftMeshEdge]
  simp only [rootEdges, partEdges, shiftShape_shiftMeshEdge]
  cases he : P e
  · simp only [ite_self]
  rcases shiftMeshEdge_endpoints z e with ⟨hs, _⟩ | ⟨hs, _⟩
  · simp only [hs, oddPart_shiftShape_eq_iff]
  · simp only [hs, oddPart_shiftShape_eq_iff,
      oddPart_edge (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P he]

/-- The family of charged masks moves by the same edge permutation. -/
theorem chargedShapes_shiftShape (P : CylinderShape w h M) :
    chargedShapes (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (shiftShape z h M P)
        (transverseSwap w h M) =
      (chargedShapes (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P (transverseSwap w h M)).map
        (shiftShape z h M).toEmbedding := by
  ext R
  obtain ⟨Q, rfl⟩ := (shiftShape z h M).surjective R
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_chargedShapes, mem_chargedShapes,
    seamCharge_shiftShape]
  refine and_congr_right fun _ => ?_
  symm
  refine (shiftMeshVertex z h M).exists_congr fun v => ?_
  rw [rootEdges_shiftShape, Equiv.apply_eq_iff_eq]

private theorem skeletonMass_map_of_invariant {V E : Type} [Fintype V] [Fintype E] (s d : E → V)
    (J : E → ℝ) (p : E → Bool) (e : Equiv.Perm (E → Bool))
    (he : ∀ Q, chargedShapes s d (e Q) p = (chargedShapes s d Q p).map e.toEmbedding)
    (hw : ∀ Q, cycleMass s d J (e Q) = cycleMass s d J Q)
    (B : Finset (E → Bool)) :
    skeletonMass s d J p (B.map e.toEmbedding) = skeletonMass s d J p B := by
  unfold skeletonMass skeletonWeight
  rw [Finset.card_map]
  symm
  refine congrArg (fun a : ℝ => 2 ^ B.card * a / ∑ Q, cycleMass s d J Q) ?_
  refine Fintype.sum_equiv e _ _ fun Q => ?_
  simp only [he, hw, Finset.map_subset_map, ← Finset.map_sdiff, Finset.card_map]

/-- Every skeleton and its isometric image have the same mass. -/
theorem transverseSkeleton_map_shiftShape (K g : ℝ) (B : Finset (CylinderShape w h M)) :
    transverseSkeleton K g M w h (B.map (shiftShape z h M).toEmbedding) =
      transverseSkeleton K g M w h B :=
  skeletonMass_map_of_invariant (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) _ _ _
    (chargedShapes_shiftShape z) (cycleMass_shiftShape z K g) B

/-- Moving the second skeleton preserves the product law for any test of the pair. -/
theorem sum_iidMass_map_shiftShape (K g : ℝ) (F : SkeletonPair w h M → ℝ) :
    letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
    let μ := transverseSkeleton K g M w h
    (∑ t, iidMass μ t * F (t.1, t.2.map (shiftShape z h M).toEmbedding)) =
      ∑ t, iidMass μ t * F t := by
  intro μ
  let _ : Fintype (Finset (CylinderShape w h M)) := inferInstance
  let e := (Equiv.refl (Finset (CylinderShape w h M))).prodCongr (shiftShape z h M).finsetCongr
  refine Fintype.sum_equiv e _ _ fun t => ?_
  change μ t.1 * μ t.2 * F (e t) = μ t.1 * μ (t.2.map (shiftShape z h M).toEmbedding) * F (e t)
  rw [show μ (t.2.map (shiftShape z h M).toEmbedding) = μ t.2 from
    transverseSkeleton_map_shiftShape z K g t.2]

end TFIMCKG
