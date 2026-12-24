module
public import TFIMCKG.OrderedFKPinSetMonotone
public import TFIMCKG.OrderedFKDyadicFreeEmbedding

/-! Monotone excess wiring survives the literal finite continuum
Poisson limit on every increasing dyadic cylinder test. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology BigOperators

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

theorem orderedFKWiredMesh_countTilt_eq_pinSetMean (M : ℕ)
    (s d : E→V) (P : Set V) (J : E→ℝ) (g : ℝ)
    (F : (GraphFKEdge V E M→Bool)→ℝ) :
    meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P) F =
      orderedFKPinSetMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
         (Prod.fst ⁻¹' P) F := by
  rw [orderedWiredMesh_countTilt_eq_pinnedTest]
  unfold orderedFKPinSetMean
  simp_rw [orderedFKPinSetRaw_eq_pinned]
  apply congrArg₂ (·/·) <;> apply Finset.sum_congr (by ext a; simp) <;> intro a _ <;> rfl

variable [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)] [Nonempty V]

theorem orderedFKWiredDyadicPhysical_indexed_mono_pins (s d : E→V)
    (P Q : Set V) (hP : P.Nonempty) (hPQ : P⊆Q)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (q : I→OrderedFKDyadicIndex (E⊕V)) (F : (I→Bool)→ℝ)
    (hF : ∀ a,|F a|≤1) (hn : ∀ a,0≤F a) (hm : Monotone F) :
    (∫ w,F (fun i=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w (q i))
      ∂orderedPhysicalFKWiredMarkLaw s d P J hJ g hg) ≤
    ∫ w,F (fun i=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w (q i))
      ∂orderedPhysicalFKWiredMarkLaw s d Q J hJ g hg := by
  apply le_of_tendsto_of_tendsto'
    (orderedFKWiredDyadicPhysical_indexed_tendsto s d P J hJ g hg q F hF)
    (orderedFKWiredDyadicPhysical_indexed_tendsto s d Q J hJ g hg q F hF)
  intro M
  rw [orderedFKWiredMesh_countTilt_eq_pinSetMean,orderedFKWiredMesh_countTilt_eq_pinSetMean]
  have hPm : (Prod.fst ⁻¹' P : Set (GraphFKVertex V M)).Nonempty := by
    obtain ⟨p,hp⟩ := hP
    exact ⟨(p,0),hp⟩
  apply orderedFKPinSetMean_mono _ _ _ (graphFKCoupling_nonneg M J g hg hJ) _ _ hPm
    (Set.preimage_mono hPQ) _ (fun _=>hn _)
  intro a b hab
  apply hm
  intro i
  change orderedFKMeshDyadicCode M a (q i) ≤ orderedFKMeshDyadicCode M b (q i)
  have hh := orderedFKMeshDyadicCode_true_mono hab (q i)
  cases ha : orderedFKMeshDyadicCode M a (q i)
  · exact Bool.false_le _
  · have hb := hh ha
    rw [hb]

end TFIMCKG
