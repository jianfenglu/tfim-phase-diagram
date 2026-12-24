module
public import TFIMCKG.OrderedFKFaceContacts
public import TFIMCKG.OrderedFKExposedFaceCover

/-! The initial exposed-face step for an actual covered spatial
source row. The parents of the arm events are literal intrinsic
FK connections; their witnesses retain both endpoint clocks. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E X : Type*} [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem orderedMeshFaceContacts_biUnion_eq_empty_iff {M : ℕ}
    (s d : E → V) (mask : E → Bool) (T : Finset V)
    (D : Finset X) (I : X → Finset V) (w : GraphFKEdge V E M → Bool) :
    orderedMeshFaceContacts s d mask (D.biUnion I) T w = ∅ ↔
      ∀ i ∈ D, orderedMeshFaceContacts s d mask (I i) T w = ∅ := by
  classical
  simp only [Finset.eq_empty_iff_forall_notMem,orderedMeshFaceContacts,Finset.mem_filter,Finset.mem_biUnion]
  aesop

/-- From an exponentially unlikely failure to cross the whole source
row, extract one short interval with the corresponding root probability
bound. The intersection product is paid by FK association. -/
theorem orderedFKMeshFaceCover_some_lowFailure {M : ℕ}
    (s d : E → V) (J : E → ℝ) (g : ℝ) (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g)
    (mask : E → Bool) (T : Finset V) (D : Finset X) (hD : D.Nonempty)
    (I : X → Finset V) (p : ℝ) (hp : 0 < p)
    (hCross : orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun w => orderedMeshFaceContacts s d mask (D.biUnion I) T w = ∅) ≤
      p^D.card * fkFreePartition (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)) :
    ∃ i ∈ D, orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun w => orderedMeshFaceContacts s d mask (I i) T w = ∅) ≤
      p * fkFreePartition (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) := by
  refine orderedFKExposedCover_some_lowFailure _ _ _ (graphFKCoupling_nonneg M J g hg hJ) D hD
    (fun i w => orderedMeshFaceContacts s d mask (I i) T w = ∅) ?_ p hp ?_
  · intro i _ w v h hv
    exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      Finset.notMem_empty x (hv ▸ (orderedMeshFaceContacts_mono s d mask (I i) T h hx))
  · rw [← orderedFKEventMass_congr _ _ _
      (fun w => orderedMeshFaceContacts s d mask (D.biUnion I) T w = ∅) _
      (orderedMeshFaceContacts_biUnion_eq_empty_iff s d mask T D I)]
    exact hCross

end TFIMCKG
