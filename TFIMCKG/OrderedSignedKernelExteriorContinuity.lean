module
public import TFIMCKG.OrderedActualPoissonSignedEnvelope

/-! The signed interior kernel is stable under L¹ changes of the true
exterior spin paths. The finite-box normalization is retained in the
same DCT theorem as the mesh transfer. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval

variable {V E H : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype E] [Fintype H]

def orderedExteriorSpinDistance (q q' : ℝ→Bool) : ℝ :=
  ∫ t in (0:ℝ)..1, |spin (q t)-spin (q' t)|

private theorem orderedExitDist_nonneg (q q' : ℝ→Bool) : 0≤orderedExteriorSpinDistance q q' :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _=>abs_nonneg _)

theorem orderedSignedEnergy_exterior_bound
    (s d : E→V) (h : H→V) (K : ℝ) (a : V→ℝ→Bool)
    (ext ext' : H→ℝ→Bool)
    (hI : ∀ j,IntervalIntegrable (fun t=>spin (a (h j) t)*spin (ext j t)) volume 0 1)
    (hI' : ∀ j,IntervalIntegrable (fun t=>spin (a (h j) t)*spin (ext' j t)) volume 0 1) :
    |orderedWorldlineSignedEnergy s d h K a ext-orderedWorldlineSignedEnergy s d h K a ext'|≤
      |K| * (∑ j,orderedExteriorSpinDistance (ext j) (ext' j)) := by
  unfold orderedWorldlineSignedEnergy
  rw [←mul_sub,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg K)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [←intervalIntegral.integral_sub (hI j) (hI' j)]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  apply le_of_eq
  unfold orderedExteriorSpinDistance
  congr 1
  funext t
  rw [← mul_sub,abs_mul]
  have hh : |spin (a (h j) t)|=1 := by cases a (h j) t <;> norm_num [spin]
  rw [hh,one_mul]

private theorem orderedSpinProductIntegral_abs_le_one (p q : ℝ→Bool) :
    |∫ t in (0:ℝ)..1,spin (p t)*spin (q t)| ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=1) (C:=1) (f:=fun t=>spin (p t)*spin (q t))
    (fun t _=>by rw [Real.norm_eq_abs,abs_mul]; cases p t <;> cases q t <;> norm_num [spin])
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using h

theorem orderedSignedEnergy_abs_bound
    (s d : E→V) (h : H→V) (K : ℝ) (a : V→ℝ→Bool) (ext : H→ℝ→Bool) :
    |orderedWorldlineSignedEnergy s d h K a ext|≤|K| * ((Fintype.card E:ℝ)+(Fintype.card H:ℝ)) := by
  unfold orderedWorldlineSignedEnergy
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg K)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  all_goals
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _,(1:ℝ) := Finset.sum_le_sum (fun _ _=>orderedSpinProductIntegral_abs_le_one _ _)
      _ = _ := by simp

theorem orderedPoissonSignedKernel_exterior_L1_tendsto
    (ν : Measure (OrderedPoissonWorldlineSample V)) [IsProbabilityMeasure ν]
    (s d : E→V) (h : H→V) (K : ℝ)
    (q : ℕ→H→ℝ→Bool) (qlim : H→ℝ→Bool)
    (hq : ∀ n j,OrderedFiniteJump (fun t=>spin (q n j t)))
    (hqlim : ∀ j,OrderedFiniteJump (fun t=>spin (qlim j t)))
    (hInt : ∀ w n j,IntervalIntegrable
      (fun t=>spin (orderedPoissonWorldlinePath w (h j) t)*spin (q n j t)) volume 0 1)
    (hIntlim : ∀ w j,IntervalIntegrable
      (fun t=>spin (orderedPoissonWorldlinePath w (h j) t)*spin (qlim j t)) volume 0 1)
    (hLim : ∀ j,Tendsto (fun n=>orderedExteriorSpinDistance (q n j) (qlim j)) atTop (𝓝 0))
    (F : OrderedPoissonWorldlineSample V→ℝ) (hF : Measurable F)
    (B : ℝ) (hB : 0≤B) (hf : ∀ w, |F w|≤B) :
    Tendsto (fun n=>orderedWorldlineTiltMean ν
      (fun w=>orderedWorldlineSignedEnergy s d h K (orderedPoissonWorldlinePath w) (q n)) F) atTop
      (𝓝 (orderedWorldlineTiltMean ν
      (fun w=>orderedWorldlineSignedEnergy s d h K (orderedPoissonWorldlinePath w) qlim) F)) := by
  let J (e : H→ℝ→Bool) := fun w=>orderedWorldlineSignedEnergy s d h K (orderedPoissonWorldlinePath w) e
  let S := fun n => |K| * ∑ j,orderedExteriorSpinDistance (q n j) (qlim j)
  have hs : Tendsto S atTop (𝓝 0) := by
    simpa [S] using (tendsto_finsetSum Finset.univ (fun (j : H) _=>hLim j)).const_mul |K|
  let R (n : ℕ) := Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d h K (q n) (hq n))
  let Rlim := Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d h K qlim hqlim)
  have hc (w : OrderedPoissonWorldlineSample V) :
      Tendsto (fun n=>J (q n) w) atTop (𝓝 (J qlim w)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    · intro n
      exact norm_nonneg _
    · intro n
      change ‖J (q n) w - J qlim w‖ ≤ S n
      rw [Real.norm_eq_abs]
      exact orderedSignedEnergy_exterior_bound s d h K (orderedPoissonWorldlinePath w) _ _ (hInt w n) (hIntlim w)
  let C := |K| * ((Fintype.card E:ℝ)+(Fintype.card H:ℝ))
  have hU (e : H→ℝ→Bool) : ∀ᵐ w ∂ν,|J e w|≤C :=
    ae_of_all _ (fun w=>orderedSignedEnergy_abs_bound s d h K (orderedPoissonWorldlinePath w) e)
  exact orderedWorldlineTiltMean_tendsto ν (fun n=>J (q n)) (fun _=>F) (J qlim) F
    C B hB (fun n=>(R n).measEnergy) (fun _=>hF) Rlim.measEnergy hF
    (fun n=>hU (q n)) (fun _=>ae_of_all _ hf) (hU qlim) (ae_of_all _ hc)
    (ae_of_all _ (fun _=>tendsto_const_nhds))

end TFIMCKG
