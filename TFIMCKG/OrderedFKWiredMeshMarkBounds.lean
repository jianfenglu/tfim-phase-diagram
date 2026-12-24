module
public import TFIMCKG.OrderedFKCenteredHaloContinuumLaw
public import TFIMCKG.OrderedFKCoarseOccupancyMeshBound

/-! Physical marked cells in a wired mesh retain their actual identities.
All pinned mesh vertices collapse to one vertex; only the vertex set
changes. The fugacity factor 2 cancels after normalizing. Consequently
the same sharp-in-volume prescribed-mark estimates as in the free mesh
apply, without incorrectly using free-to-wired stochastic domination to
bound bridge occupancy from above. -/
@[expose] public noncomputable section
namespace TFIMCKG
set_option linter.style.haveILetI false
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E]

theorem orderedFKWiredMesh_countTilt_eq_quotientFree (M : ℕ)
    (s d : E→V) (P : Set V) (hP : P.Nonempty)
    (J : E→ℝ) (g : ℝ) (F : (GraphFKEdge V E M→Bool)→ℝ) :
    let T : Set (GraphFKVertex V M) := Prod.fst ⁻¹' P
    letI : Fintype (OrderedWireQuotientVertex T) := Fintype.ofFinite _
    meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P) F =
      fkFreeAverage (orderedWireCollapse T∘graphFKSrc s) (orderedWireCollapse T∘graphFKDst d)
        (graphFKCoupling M J g) F := by
  dsimp only
  let T : Set (GraphFKVertex V M) := Prod.fst ⁻¹' P
  letI : Fintype (OrderedWireQuotientVertex T) := Fintype.ofFinite _
  let Q : Finset (GraphFKVertex V M) := Finset.univ.filter (fun z=>z.1∈P)
  let c := graphFKCoupling (V:=V) M J g
  let S := graphFKSrc (M:=M) s
  let D := graphFKDst (M:=M) d
  let p := orderedWireCollapse T
  have hT : T.Nonempty := by
    obtain ⟨x,hx⟩ := hP
    exact ⟨(x,0),hx⟩
  have hQ : (Q : Set (GraphFKVertex V M))=T := by ext x; simp [Q,T]
  have hW (a : GraphFKEdge V E M→Bool) :
      fkFreeBondMarginal (p∘S) (p∘D) c a=2*fkPinnedBondWeight S D Q ∅ c true a := by
    have hFree : fkFreeBondMarginal (p∘S) (p∘D) c a=
        (2:ℝ)^Nat.card (Quotient (fkClusterSetoid (p∘S) (p∘D) a))*fkBondWeight c a := by
      unfold fkFreeBondMarginal
      rw [Nat.card_eq_fintype_card]
      exact fkFreeBondWeight_eq_two_pow_clusters _ _ _ _
    rw [hFree, fkPinnedBondWeight_plus_eq_unpinned_count,Finset.coe_empty,Set.union_empty,hQ,
      orderedWireCollapse_fugacityFactor S D a T hT]
    ring
  rw [orderedWiredMesh_countTilt_eq_pinnedTest]
  change ((∑ w,fkPinnedBondWeight S D Q ∅ c true w*F w)/∑ w,fkPinnedBondWeight S D Q ∅ c true w)=
    fkFreeAverage (p∘S) (p∘D) c F
  unfold fkFreeAverage fkFreePartition
  simp_rw [hW,mul_assoc,←Finset.mul_sum]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]
  apply congrArg₂ (·/·) <;> apply Finset.sum_congr (by ext a; simp) <;> intro a _ <;> rfl

theorem orderedFKWiredMesh_prescribedMarks_probability_le (M : ℕ)
    (s d : E→V) (P : Set V) (hP : P.Nonempty)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (S : Finset (GraphFKEdge V E M)) :
    meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P)
      (fun w=>if orderedFKPrescribedMarks S orderedFKMeshMarkBit w then 1 else 0)≤
      ∏ e∈S,orderedFKMeshMarkRate J g e/((M:ℝ)+1) := by
  rw [orderedFKWiredMesh_countTilt_eq_quotientFree M s d P hP]
  let T : Set (GraphFKVertex V M) := Prod.fst ⁻¹' P
  letI : Fintype (OrderedWireQuotientVertex T) := Fintype.ofFinite _
  let i := orderedWireCollapse T∘graphFKSrc (M:=M) s
  let j := orderedWireCollapse T∘graphFKDst (M:=M) d
  let U := graphFKCoupling (V:=V) M J g
  have hU := graphFKCoupling_nonneg (V:=V) M J g hg hJ
  have h := orderedFKEventMass_mixedMarks_le i j U hU (fun _=>True) S orderedFKMeshMarkBit
    (fun _ _ _ _=>Iff.rfl)
  have hZ : orderedFKEventMass i j U (fun _=>True)=fkFreePartition i j U := by
    simp [orderedFKEventMass,fkFreePartition]
  simp only [true_and,hZ] at h
  change fkFreeAverage i j U _≤_
  rw [orderedFKFreeAverage_indicator_eq_mass]
  apply (div_le_iff₀ (fkFreePartition_pos i j U hU)).2
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (fkFreePartition_pos i j U hU).le
  apply Finset.prod_le_prod₀
  · intro e _
    exact orderedFKPrescribedMarkUpper_nonneg (hU e) _
  · intro e _
    exact orderedFKMeshMarkUpper_rate M J hJ g hg e

end TFIMCKG
