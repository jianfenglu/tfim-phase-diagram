module
public import TFIMCKG.DisorderedLPPLMetricBridge
public import TFIMCKG.OrderedFKClusterInternal

/-! The comparison radius is the spatial sup radius on the
original finite Trotter mesh, unchanged along temporal edges. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {L M : ℕ}

def orderedTrotterSupMetric (b : Boundary) (x y : FKTrotterVertex L M) : ℕ :=
  max (disorderedCoordinateDistance b x.1.1 y.1.1) (disorderedCoordinateDistance b x.1.2 y.1.2)

@[simp] theorem orderedTrotterSupMetric_zero (b : Boundary) (x : FKTrotterVertex L M) :
    orderedTrotterSupMetric b x x=0 := by simp [orderedTrotterSupMetric]

theorem orderedTrotterSupMetric_symm (b : Boundary) (x y : FKTrotterVertex L M) :
    orderedTrotterSupMetric b x y=orderedTrotterSupMetric b y x := by
  unfold orderedTrotterSupMetric
  rw [disorderedCoordinateDistance_comm b x.1.1 y.1.1, disorderedCoordinateDistance_comm b x.1.2 y.1.2]

theorem orderedTrotterSupMetric_tri (b : Boundary) (x y z : FKTrotterVertex L M) :
    orderedTrotterSupMetric b x z≤orderedTrotterSupMetric b x y+orderedTrotterSupMetric b y z := by
  unfold orderedTrotterSupMetric
  apply max_le
  · exact (disorderedCoordinateDistance_triangle b x.1.1 y.1.1 z.1.1).trans
      (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (disorderedCoordinateDistance_triangle b x.1.2 y.1.2 z.1.2).trans
      (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

theorem orderedTrotterSupMetric_step (b : Boundary) (e : FKTrotterEdge L M b) :
    orderedTrotterSupMetric b (fkTrotterSrc e) (fkTrotterDst e)≤1 := by
  rcases e with ⟨e,t⟩|⟨x,t⟩
  · have h := disorderedAdjacent_distance b _ _ (simonSpatial_adjacent_of_bond e)
    change disorderedCoordinateDistance b (spinSpatialSrc e).1 (spinSpatialDst e).1 +
      disorderedCoordinateDistance b (spinSpatialSrc e).2 (spinSpatialDst e).2≤1 at h
    change max (disorderedCoordinateDistance b (spinSpatialSrc e).1 (spinSpatialDst e).1)
      (disorderedCoordinateDistance b (spinSpatialSrc e).2 (spinSpatialDst e).2)≤1
    exact max_le (by omega) (by omega)
  · simp [orderedTrotterSupMetric,fkTrotterSrc,fkTrotterDst]

theorem orderedTrotterSupMetric_near (b : Boundary) (x : FKTrotterVertex L M) (e : FKTrotterEdge L M b) :
    orderedTrotterSupMetric b x (fkTrotterSrc e)≤orderedTrotterSupMetric b x (fkTrotterDst e)+1 ∧
    orderedTrotterSupMetric b x (fkTrotterDst e)≤orderedTrotterSupMetric b x (fkTrotterSrc e)+1 := by
  have h := orderedTrotterSupMetric_step b e
  have hs := orderedTrotterSupMetric_symm b (fkTrotterSrc e) (fkTrotterDst e)
  exact ⟨(orderedTrotterSupMetric_tri b x (fkTrotterDst e) (fkTrotterSrc e)).trans
      (Nat.add_le_add_left (hs ▸ h) _),
    (orderedTrotterSupMetric_tri b x (fkTrotterSrc e) (fkTrotterDst e)).trans
      (Nat.add_le_add_left h _)⟩

theorem orderedTrotterSmallCluster_occupancy
    (b : Boundary) (w : FKTrotterEdge L M b→Bool) (R : ℕ) (B : Finset (Site L))
    (c : Quotient (fkClusterSetoid fkTrotterSrc fkTrotterDst w))
    (hSmall : orderedFKSmallCluster fkTrotterSrc fkTrotterDst w (orderedTrotterSupMetric b) R c) :
    orderedBlockClusterOccupancy B (fun x=>Quotient.mk (fkClusterSetoid fkTrotterSrc fkTrotterDst w) (x,0)) c
      ≤ ((8*R+1:ℕ):ℝ)^2 := by
  let S := B.filter (fun x=>Quotient.mk (fkClusterSetoid fkTrotterSrc fkTrotterDst w) (x,0)=c)
  have hEq : orderedBlockClusterOccupancy B
      (fun x=>Quotient.mk (fkClusterSetoid fkTrotterSrc fkTrotterDst w) (x,0)) c=(S.card:ℝ) := by
    unfold orderedBlockClusterOccupancy
    apply congrArg (Nat.cast : ℕ→ℝ)
    apply congrArg Finset.card
    ext x
    simp [S]
  rw [hEq]
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    have hx' : (x,(0 : Fin (M+1)))∈orderedFKClusterSites fkTrotterSrc fkTrotterDst w c :=
      (Finset.mem_filter.mp hx).2
    have hSub : S⊆spinLightConeBall b x (4*R) := by
      intro y hy
      have hy' : (y,(0 : Fin (M+1)))∈orderedFKClusterSites fkTrotterSrc fkTrotterDst w c :=
        (Finset.mem_filter.mp hy).2
      have h := hSmall (x,0) hx' (y,0) hy'
      rw [mem_spinLightConeBall_iff_dist,←disorderedLatticeDistance_eq_graph]
      unfold disorderedLatticeDistance
      change max (disorderedCoordinateDistance b x.1 y.1) (disorderedCoordinateDistance b x.2 y.2)<2*R at h
      have h1 := (le_max_left (disorderedCoordinateDistance b x.1 y.1)
        (disorderedCoordinateDistance b x.2 y.2)).trans_lt h
      have h2 := (le_max_right (disorderedCoordinateDistance b x.1 y.1)
        (disorderedCoordinateDistance b x.2 y.2)).trans_lt h
      omega
    have hc := (Finset.card_le_card hSub).trans (card_spinLightConeBall_le_square b x (4*R))
    have hRad : 2*(4*R)+1=8*R+1 := by omega
    rw [hRad] at hc
    exact_mod_cast hc
  · have h0 : S.card=0 := Finset.not_nonempty_iff_eq_empty.mp hS ▸ rfl
    simp [h0]; positivity

end TFIMCKG
