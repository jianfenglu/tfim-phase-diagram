module
public import TFIMCKG.CriticalSimonTorusEmbedding
public import Mathlib.Data.Nat.Dist
/-! Ordinary Manhattan and wrapped Manhattan distances on the exact
finite square carriers. The one-edge and triangle conditions used
by the safe-site proofs are not extra statistical assumptions. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def disorderedCoordinateDistance {N : ℕ} (b : Boundary) (x y : Fin N) : ℕ :=
  match b with
  | .free => Nat.dist x.val y.val
  | .periodic => min (Nat.dist x.val y.val) (N-Nat.dist x.val y.val)

def disorderedLatticeDistance {N : ℕ} (b : Boundary) (x y : Site N) : ℕ :=
  disorderedCoordinateDistance b x.1 y.1+disorderedCoordinateDistance b x.2 y.2

theorem disorderedCoordinateDistance_triangle {N : ℕ} (b : Boundary) (x y z : Fin N) :
    disorderedCoordinateDistance b x z ≤ disorderedCoordinateDistance b x y+disorderedCoordinateDistance b y z := by
  cases b
  · exact Nat.dist.triangle_inequality _ _ _
  · have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    unfold disorderedCoordinateDistance Nat.dist
    simp only [min_def]
    split_ifs <;> omega

@[simp]
theorem disorderedCoordinateDistance_self {N : ℕ} (b : Boundary) (x : Fin N) :
    disorderedCoordinateDistance b x x=0 := by
  cases b <;> simp [disorderedCoordinateDistance]

theorem disorderedCoordinateDistance_comm {N : ℕ} (b : Boundary) (x y : Fin N) :
    disorderedCoordinateDistance b x y=disorderedCoordinateDistance b y x := by
  cases b <;> simp only [disorderedCoordinateDistance,Nat.dist_comm x.val y.val]

theorem disorderedLatticeDistance_triangle {N : ℕ} (b : Boundary) (x y z : Site N) :
    disorderedLatticeDistance b x z ≤ disorderedLatticeDistance b x y+disorderedLatticeDistance b y z := by
  unfold disorderedLatticeDistance
  have h₁ := disorderedCoordinateDistance_triangle b x.1 y.1 z.1
  have h₂ := disorderedCoordinateDistance_triangle b x.2 y.2 z.2
  omega

@[simp]
theorem disorderedLatticeDistance_self {N : ℕ} (b : Boundary) (x : Site N) :
    disorderedLatticeDistance b x x=0 := by simp [disorderedLatticeDistance]

theorem disorderedLatticeDistance_comm {N : ℕ} (b : Boundary) (x y : Site N) :
    disorderedLatticeDistance b x y=disorderedLatticeDistance b y x := by
  unfold disorderedLatticeDistance
  rw [disorderedCoordinateDistance_comm b x.1 y.1,disorderedCoordinateDistance_comm b x.2 y.2]

theorem disorderedCoordinateNeighbor_distance {N : ℕ} (b : Boundary) (x y : Fin N)
    (h : coordinateNeighbor b x y=true) : disorderedCoordinateDistance b x y≤1 := by
  cases b
  · simp only [coordinateNeighbor,decide_eq_true_eq] at h
    rcases h with h|h <;> simp only [disorderedCoordinateDistance,Nat.dist] <;> omega
  · have hx := x.isLt
    have hy := y.isLt
    simp only [coordinateNeighbor,decide_eq_true_eq] at h
    unfold disorderedCoordinateDistance
    rcases h with h|h
    · by_cases hh : x.val+1<N
      · rw [Nat.mod_eq_of_lt hh] at h
        apply (min_le_left _ _).trans
        unfold Nat.dist
        omega
      · have he : x.val+1=N := by omega
        rw [he,Nat.mod_self] at h
        apply (min_le_right _ _).trans
        unfold Nat.dist
        omega
    · by_cases hh : y.val+1<N
      · rw [Nat.mod_eq_of_lt hh] at h
        apply (min_le_left _ _).trans
        unfold Nat.dist
        omega
      · have he : y.val+1=N := by omega
        rw [he,Nat.mod_self] at h
        apply (min_le_right _ _).trans
        unfold Nat.dist
        omega

theorem disorderedAdjacent_distance {N : ℕ} (b : Boundary) (x y : Site N)
    (h : adjacent b x y=true) : disorderedLatticeDistance b x y≤1 := by
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h.2 with ⟨h,hN⟩|⟨h,hN⟩
  · unfold disorderedLatticeDistance
    rw [h,disorderedCoordinateDistance_self,zero_add]
    exact disorderedCoordinateNeighbor_distance b _ _ hN
  · unfold disorderedLatticeDistance
    rw [h,disorderedCoordinateDistance_self,add_zero]
    exact disorderedCoordinateNeighbor_distance b _ _ hN

theorem disorderedEdge_distance_step {N : ℕ} (b : Boundary) (x : Site N)
    (e : Finset (Site N)) (he : e∈bonds N b) (u : Site N) (hu : u∈e)
    (v : Site N) (hv : v∈e) :
    disorderedLatticeDistance b x v ≤ disorderedLatticeDistance b x u+1 := by
  let e₀ : SpinSpatialBond N b := ⟨e,he⟩
  have hPair := fkSpatialEdgePair_unordered e₀
  change e={spinSpatialSrc e₀,spinSpatialDst e₀} at hPair
  rw [hPair] at hu hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  have hA := disorderedAdjacent_distance b _ _ (simonSpatial_adjacent_of_bond e₀)
  have huv : disorderedLatticeDistance b u v≤1 := by
    rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv]
    · simp
    · exact hA
    · rw [disorderedLatticeDistance_comm]
      exact hA
    · simp
  exact (disorderedLatticeDistance_triangle b x u v).trans (Nat.add_le_add_left huv _)

end TFIMCKG
