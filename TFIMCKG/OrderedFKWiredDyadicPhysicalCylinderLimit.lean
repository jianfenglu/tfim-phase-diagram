module
public import TFIMCKG.OrderedFKWiredStablePathLimit
public import TFIMCKG.OrderedFKDyadicMeshStability

/-! Finite local occupancy cylinders of the literal normalized wired
mark law are exact limits of the true wired mesh occupancy cylinders. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators NNReal Topology

variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)] [Nonempty V]

theorem orderedFKWiredDyadicPhysical_cylinder_tendsto (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (S : Finset (OrderedFKDyadicIndex (E⊕V))) (F : (S→Bool)→ℝ) (hF : ∀ a,|F a|≤1) :
    Tendsto (fun M : ℕ=>meshCountTiltedMean M (graphMeshTrotterOpen M J g)
      (graphMeshUnpinnedClusters M s d P) (fun ω=>F (fun z=>orderedFKMeshDyadicCode M ω z.val))) atTop
      (𝓝 (∫ w,F (fun z=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w z.val)
        ∂orderedPhysicalFKWiredMarkLaw s d P J hJ g hg)) := by
  rw [orderedPhysicalFKWiredMarkLaw_integral s d P J hJ g hg ∅ (by simp)]
  let r := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let p (c : E⊕V) := orderedGraphPhysicalTagMass J hJ g hg c
  have hp : ∑ c,p c=1 := orderedGraphPhysicalTagMass_sum J hJ g hg
  have he (c : E⊕V) : r*p c=graphPoissonMarkIntensity J hJ g hg.le c :=
    orderedGraphPhysicalTagMass_total_mul J hJ g hg c
  apply orderedFKWired_tendsto_stable_path s d J hJ g hg P r p hp
  · intro e
    rw [← NNReal.coe_mul,he]
    rfl
  · intro x
    rw [← NNReal.coe_mul,he]
    rfl
  · intro M a
    exact hF _
  · filter_upwards [markedPoissonCircle_ae_timeSupport r p hp ∅] with w hw
    filter_upwards [orderedFKMeshDyadicCode_eventually w (fun i=>(hw i).1) S] with M hM
    apply congrArg F
    funext z
    exact hM z.val z.property

end TFIMCKG
