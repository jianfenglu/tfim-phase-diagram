module
public import TFIMCKG.OrderedAnnulusUniquenessLimit

/-! Passing a uniform finite-mesh two-arm estimate to the actual
normalized common Poisson FK law, rather than passing exploring
profiles or taking limits of conditional probabilities. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology BigOperators NNReal

variable {V E : Type*} [Fintype V] [Fintype E] [Nonempty V]
variable [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]

def orderedMeshTwoArmRate (s d : E → V) (H : E → Bool) (A B : V → Prop)
    (J : E → ℝ) (g : ℝ) (M : ℕ) : ℝ :=
  fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    (fun a => if orderedMeshTwoArmFailure s d H A B a then 1 else 0)

def orderedCircleTwoArmRate (s d : E → V) (H : E → Bool) (A B : V → Prop)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 ≤ g) : ℝ :=
  commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg)
    (circleGraphMarkedClusters s d ∅)
    (fun w => if orderedCircleTwoArmFailure s d H A B w then 1 else 0)

theorem orderedAnnulusTwoArm_tendsto (s d : E → V) (H : E → Bool) (A B : V → Prop)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g) :
    Tendsto (orderedMeshTwoArmRate s d H A B J g) atTop
      (𝓝 (orderedCircleTwoArmRate s d H A B J hJ g hg.le)) := by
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
  · filter_upwards [orderedAnnulusCommonSample_twoArm s d H A B r p hp] with w hw
    filter_upwards [hw] with M hM
    by_cases h : orderedCircleTwoArmFailure s d H A B w
    · simp [h,hM.mpr h]
    · have h' : ¬orderedMeshTwoArmFailure s d H A B (graphPoissonSampleOpen w.2 M) := fun H => h (hM.mp H)
      simp [h,h']

theorem orderedAnnulusTwoArm_limit_upper (s d : E → V) (H : E → Bool) (A B : V → Prop)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g) (ε : ℝ)
    (h : ∀ᶠ M in atTop, orderedMeshTwoArmRate s d H A B J g M ≤ ε) :
    orderedCircleTwoArmRate s d H A B J hJ g hg.le ≤ ε :=
  le_of_tendsto (orderedAnnulusTwoArm_tendsto s d H A B J hJ g hg) h

end TFIMCKG
