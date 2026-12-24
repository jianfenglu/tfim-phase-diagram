module
public import TFIMCKG.OrderedFKDyadicMeshStability
public import TFIMCKG.OrderedFKStableObservableLimit

/-! Arbitrary bounded tests of finitely many physical dyadic coordinates
have the exact fixed-volume Trotter limit under the native normalized
physical continuum mark law. No spatial exhaustion is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators NNReal Topology

variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)] [Nonempty V]

theorem orderedFKDyadicPhysical_cylinder_tendsto (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (S : Finset (OrderedFKDyadicIndex (E⊕V))) (F : (S→Bool)→ℝ)
    (hF : ∀ a,|F a|≤1) :
    Tendsto (fun M : ℕ => fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
       (fun ω=>F (fun z=>orderedFKMeshDyadicCode M ω z.val))) atTop
      (𝓝 (∫ w,F (fun z=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w z.val)
        ∂orderedPhysicalFKFreeMarkLaw s d J hJ g hg)) := by
  rw [orderedPhysicalFKFreeMarkLaw_integral s d J hJ g hg ∅ (by simp)]
  let r := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let p (c : E⊕V) := orderedGraphPhysicalTagMass J hJ g hg c
  have hr : r ≠ 0 := by
    have h := Finset.single_le_sum (s:=(Finset.univ : Finset (E⊕V)))
      (f:=graphPoissonMarkIntensity J hJ g hg.le) (fun _ _=>zero_le)
      (Finset.mem_univ (.inr (Classical.choice ‹Nonempty V›)))
    exact ((show 0<(⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le h).ne'
  have hp : ∑ c,p c=1 := orderedGraphPhysicalTagMass_sum J hJ g hg
  have he (c : E⊕V) : r*p c=graphPoissonMarkIntensity J hJ g hg.le c := by
    change r * (graphPoissonMarkIntensity J hJ g hg.le c / r) = _
    rw [mul_comm,div_mul_cancel₀ _ hr]
  apply orderedFK_tendsto_stable_path s d J hJ g hg r p hp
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
