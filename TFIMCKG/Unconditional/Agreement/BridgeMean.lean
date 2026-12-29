module
public import TFIMCKG.Unconditional.Agreement.MeshPressure
public import TFIMCKG.OrderedFKPinSetDyadicMonotone
public import TFIMCKG.Unconditional.Sharpness.Conditional

/-! Single-bond observables and the bridge count in a finite mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E]

omit [Fintype V] in
theorem orderedFKPinSetMean_sum {I : Type} (s d : E → V) (J : E → ℝ) (P : Set V)
    (S : Finset I) (F : I → (E → Bool) → ℝ) :
    orderedFKPinSetMean s d J P (fun a => ∑ i ∈ S, F i a) =
      ∑ i ∈ S, orderedFKPinSetMean s d J P (F i) := by
  unfold orderedFKPinSetMean
  simp_rw [Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

omit [Fintype V] in
theorem orderedFKPinSetMean_sub (s d : E → V) (J : E → ℝ) (P : Set V)
    (F G : (E → Bool) → ℝ) :
    orderedFKPinSetMean s d J P (fun a => F a - G a) =
      orderedFKPinSetMean s d J P F - orderedFKPinSetMean s d J P G := by
  simp only [orderedFKPinSetMean, mul_sub, Finset.sum_sub_distrib, sub_div]

omit [Fintype V] in
theorem orderedFKPinSetMean_nonneg (s d : E → V) (J : E → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (P : Set V) (F : (E → Bool) → ℝ) (hF : ∀ a, 0 ≤ F a) :
    0 ≤ orderedFKPinSetMean s d J P F :=
  div_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (orderedFKPinSetRaw_nonneg s d J hJ P a) (hF a))
    (orderedFKPinSetRaw_sum_pos s d J hJ P).le

namespace Agreement

open Sharpness.Law

/-- Mean of a single mesh edge under a specified set of pinned spatial rods. -/
def meshEdge (M : ℕ) (s d : E → V) (P : Set V) (K g : ℝ) (i : GraphFKEdge V E M) : ℝ :=
  orderedFKPinSetMean (graphFKSrc s) (graphFKDst d)
    (graphFKCoupling M (fun _ => K) g) (Prod.fst ⁻¹' P) (bit i)

theorem meshEdge_free (M : ℕ) (s d : E → V) (K g : ℝ) (i : GraphFKEdge V E M) :
    meshEdge M s d ∅ K g i = fkFreeAverage (graphFKSrc s) (graphFKDst d)
      (graphFKCoupling M (fun _ => K) g) (bit i) := by
  rw [meshEdge, Set.preimage_empty, orderedFKPinSetMean_empty]

theorem meshEdge_nonneg (M : ℕ) (s d : E → V) (P : Set V) {K g : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (i : GraphFKEdge V E M) : 0 ≤ meshEdge M s d P K g i :=
  orderedFKPinSetMean_nonneg _ _ _ (graphFKCoupling_nonneg M _ g hg (fun _ => hK))
    _ _ (bit_nonneg i)

theorem meshEdge_le (M : ℕ) (s d : E → V) (P : Set V) {K g : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (i : GraphFKEdge V E M) :
    meshEdge M s d ∅ K g i ≤ meshEdge M s d P K g i := by
  rw [meshEdge_free]
  exact fkFreeAverage_le_orderedFKPinSetMean _ _ _
    (graphFKCoupling_nonneg M _ g hg (fun _ => hK)) _ _ (bit_nonneg i) (bit_mono i)

theorem meshEdge_bridge_le (M : ℕ) (s d : E → V) (P : Set V) {K g : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (e : E) (t : Fin (M+1)) :
    meshEdge M s d P K g (.inl (e,t)) ≤ 2*K / ((M:ℝ)+1) := by
  rcases P.eq_empty_or_nonempty with rfl|hP
  · rw [meshEdge_free]
    simpa only [orderedFKPrescribedMarks, Finset.mem_singleton, forall_eq, orderedFKMeshMarkBit,
      Finset.prod_singleton, orderedFKMeshMarkRate] using!
      orderedFKMesh_prescribedMarks_probability_le M s d (fun _ => K) (fun _ => hK) g hg
        {Sum.inl (e,t)}
  · rw [meshEdge, ← orderedFKWiredMesh_countTilt_eq_pinSetMean]
    simpa only [orderedFKPrescribedMarks, Finset.mem_singleton, forall_eq, orderedFKMeshMarkBit,
      Finset.prod_singleton, orderedFKMeshMarkRate] using!
      orderedFKWiredMesh_prescribedMarks_probability_le M s d P hP (fun _ => K)
        (fun _ => hK) g hg {Sum.inl (e,t)}

theorem meshBridgeMean_eq_sum (M : ℕ) (s d : E → V) (P : Set V) (K g : ℝ) :
    meshBridgeMean M s d (Prod.fst ⁻¹' P) K g =
      ∑ e, ∑ t, meshEdge M s d P K g (.inl (e,t)) := by
  unfold meshBridgeMean meshBridges meshEdge bit
  simp_rw [orderedFKPinSetMean_sum]

theorem meshBridgeMean_mem (M : ℕ) (s d : E → V) (P : Set V) {K g : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) :
    meshBridgeMean M s d (Prod.fst ⁻¹' P) K g ∈ Set.Icc 0 (Fintype.card E * (2*K)) := by
  rw [meshBridgeMean_eq_sum]
  constructor
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      meshEdge_nonneg M s d P hK hg _
  · calc
      _ ≤ ∑ _e : E, ∑ _t : Fin (M+1), 2*K / ((M:ℝ)+1) := Finset.sum_le_sum fun e _ =>
        Finset.sum_le_sum fun t _ => meshEdge_bridge_le M s d P hK hg e t
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp

end Agreement
end TFIMCKG
