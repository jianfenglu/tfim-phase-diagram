module
public import TFIMCKG.OrderedFKFaceArmStabilization
public import TFIMCKG.OrderedFKStableObservableLimit

/-! Fixed-volume convergence of the exactly normalized failure
probability for whole exposed-face arms at the physical mark rates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators NNReal Topology

variable {V E : Type*} [Fintype V] [Fintype E] [Nonempty V]
variable [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]

def orderedMeshFaceArmFailure (s d : E → V) (J : E → ℝ) (g : ℝ) (A B : V → Prop) (M : ℕ) : ℝ :=
  fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    (fun a => if ¬orderedMeshFaceArmAsCross s d A B a then 1 else 0)

def orderedCircleFaceArmFailure (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (g : ℝ) (hg : 0 ≤ g) (A B : V → Prop) : ℝ :=
  commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg)
    (circleGraphMarkedClusters s d ∅)
    (fun w => if ¬orderedCircleFaceArmAsCross s d A B w then 1 else 0)

theorem orderedMeshFaceArmFailure_tendsto (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (g : ℝ) (hg : 0 < g) (A B : V → Prop) :
    Tendsto (orderedMeshFaceArmFailure s d J g A B) atTop
      (𝓝 (orderedCircleFaceArmFailure s d J hJ g hg.le A B)) := by
  let r := graphPoissonTotalIntensity (V := V) J hJ g hg.le
  let p (c : E ⊕ V) := graphPoissonMarkIntensity J hJ g hg.le c / r
  have hr : r ≠ 0 := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (E ⊕ V)))
      (f := graphPoissonMarkIntensity J hJ g hg.le) (fun _ _ => zero_le)
      (Finset.mem_univ (.inr (Classical.choice ‹Nonempty V›)))
    exact ((show 0 < (⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le h).ne'
  have hp : ∑ i, p i = 1 := by
    simp only [p,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hr
  have he (c : E ⊕ V) : r*p c = graphPoissonMarkIntensity J hJ g hg.le c := by
    simp [p,mul_div_assoc',mul_comm,mul_div_cancel_right₀ _ hr]
  apply orderedFK_tendsto_stable_path s d J hJ g hg r p hp
  · intro e
    rw [← NNReal.coe_mul,he]
    rfl
  · intro x
    rw [← NNReal.coe_mul,he]
    rfl
  · intro M a
    split <;> norm_num
  · filter_upwards [orderedGraphPoissonSample_faceArm_eventually s d A B r p hp] with w hw
    filter_upwards [hw] with M hM
    by_cases h : orderedCircleFaceArmAsCross s d A B w
    · simp [h,hM.mpr h]
    · have h' : ¬orderedMeshFaceArmAsCross s d A B (graphPoissonSampleOpen w.2 M) := fun H => h (hM.mp H)
      simp [h,h']

end TFIMCKG
