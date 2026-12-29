module

public import TFIMCKG.OrderedGhostSplit

/-!
# A plus wall dominates any larger magnetic domain

At strictly positive uniform field, each exterior site has a direct
supported link to the permanent ghost on every time slice. Thus the
maximal exterior condition sends all crossing edges to the ghost, with
the original couplings. The argument permits zero spatial coupling.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Plus
open Filter
open scoped Classical Topology

private theorem free_le_max {V T I O : Type} [Fintype V] [Fintype T] [Fintype I] [Fintype O]
    (e : I ⊕ O ≃ T) (s d : T → V) (J : T → ℝ) (hJ : ∀ i, 0 ≤ J i) (x y : V) :
    fkFreeAverage s d J (fun a => if fkIntrinsicConnected s d a x y then 1 else 0) ≤
      fkLocalConnectionMean e s d J x y (fkMaxExterior (J ∘ e)) := by
  have h := fkConditionalConnection_mem_local_Icc e s d J hJ (fun _ => True)
    (fun _ => True) (fun _ => Iff.rfl)
    (fkConditionalPartition_pos_of_allClosed s d J hJ (fun _ => True) trivial) x y
  simpa only [fkConditionalConnection, fkFreeAverage, fkFreePartition, true_and,
    ite_true, mul_ite, mul_one, mul_zero] using h.2

section Domain
variable {V U E F X H : Type} [Fintype V] [Fintype U] [Fintype E] [Fintype F]
  [Fintype X] [Fintype H]

private theorem split_mesh (M : ℕ)
    (s d : E → V) (p q : F → U) (a : X → V) (b : X → U) (l : H → U)
    {K v B g : ℝ} (hK : 0 ≤ K) (hv : 0 < v) (hB : 0 ≤ B) (hg : 0 < g) (x : V) :
    orderedLocalGhostMeshMean M (orderedGhostPhysSrc s p a) (orderedGhostPhysDst d q b)
      (orderedGhostPhysField id (Sum.elim id l)) (fun _ => K)
      (Sum.elim (fun _ => v) (Sum.elim (fun _ => v) (fun _ => B))) g (.inl x) 0 ≤
    orderedLocalGhostMeshMean M s d (Sum.elim id a) (fun _ => K)
      (Sum.elim (fun _ => v) (fun _ => K)) g x 0 := by
  let J : (E ⊕ F) ⊕ X → ℝ := Sum.elim (Sum.elim (fun _ => K) (fun _ => K)) (fun _ => K)
  let D : V ⊕ (U ⊕ H) → ℝ := Sum.elim (fun _ => v) (Sum.elim (fun _ => v) (fun _ => B))
  let A := ghostTrotterStrength (V := V ⊕ U) M J g D
  have hJ : J = fun _ => K := by funext i; rcases i with (i | i) | i <;> rfl
  have hA : ∀ i, 0 ≤ A i := by
    rintro (i | ⟨i,t⟩)
    · exact graphFKCoupling_nonneg M J g hg (by rw [hJ]; exact fun _ => hK) i
    · have h : 0 ≤ D i := by rcases i with i | i | i <;> first | exact hv.le | exact hB
      exact div_nonneg h (by positivity)
  let e := orderedGhostSpatialSplit V U E F V (U ⊕ H) X M
  rw [← hJ]
  refine (free_le_max e _ _ A hA _ _).trans_eq ?_
  refine orderedGhostSplit_max_eq_plus M s d p q a b id (Sum.elim id l)
    (fun _ => K) (fun _ => K) (fun _ => K) (fun _ => v)
    (Sum.elim (fun _ => v) (fun _ => B)) g hA x 0 ?_
  rintro ⟨y,t⟩
  refine Relation.EqvGen.rel _ _ ⟨.inr (.inl y,t), ?_, rfl, rfl⟩
  apply decide_eq_true
  change 0 < v / ((M : ℝ) + 1)
  exact div_pos hv (by positivity)

/-- At positive field v, the exterior of a subgraph can be replaced by a
plus wall while retaining the field at every interior site. -/
theorem split_quantum (s d : E → V) (p q : F → U) (a : X → V) (b : X → U) (l : H → U)
    {K v B g : ℝ} (hK : 0 ≤ K) (hv : 0 < v) (hB : 0 ≤ B) (hg : 0 < g) (x : V) :
    orderedLocalGhostQuantumMean (orderedGhostPhysSrc s p a) (orderedGhostPhysDst d q b)
      (orderedGhostPhysField id (Sum.elim id l)) (fun _ => K)
      (Sum.elim (fun _ => v) (Sum.elim (fun _ => v) (fun _ => B))) g (.inl x) ≤
    orderedLocalGhostQuantumMean s d (Sum.elim id a) (fun _ => K)
      (Sum.elim (fun _ => v) (fun _ => K)) g x := by
  refine le_of_tendsto_of_tendsto'
    (orderedLocalGhostMeshMean_tendsto _ _ _ _ _ g hg _ (fun _ => 0))
    (orderedLocalGhostMeshMean_tendsto _ _ _ _ _ g hg _ (fun _ => 0)) ?_
  exact fun M => split_mesh M s d p q a b l hK hv hB hg x

end Domain
end TFIMCKG.Plus
