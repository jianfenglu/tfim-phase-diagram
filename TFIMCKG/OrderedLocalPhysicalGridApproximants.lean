module
public import TFIMCKG.OrderedMultitimeCylinderApproximation
public import TFIMCKG.OrderedNormalizedTiltGridLipschitz

/-! The sparse tilt and the original signed local kernel admit finite
rational-coordinate approximations. The auxiliary grid changes only
the outside worldlines in the conditional kernel. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal BigOperators Interval

variable {I J : Type}

theorem orderedFiniteRationalObservable_of_queries [Fintype J]
    (idx : J→I) (F : (J→Bool)→ℝ) :
    OrderedFiniteRationalObservable (fun X=>F (X∘idx)) := by
  let S := (Finset.univ : Finset J).image idx
  exact ⟨S,fun u=>F (fun j=>u ⟨idx j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩),rfl⟩

def orderedRationalRodGrid (M : ℕ) (X : OrderedRationalRodArray I) (x : I) (t : ℝ) : Bool :=
  X (x,orderedRationalMeshTime M (halfOpenCircleCell M t))

theorem orderedRationalRodGrid_read (M : ℕ) (p : I→ℝ→Bool) (x : I) :
    orderedRationalRodGrid M (orderedWorldlineRationalRead p) x =
      orderedWorldlineGridHold M (p x) := by
  funext t
  simp only [orderedRationalRodGrid,orderedWorldlineRationalRead,orderedRationalMeshTime_real,
    orderedWorldlineGridHold]

def orderedRationalSparseTiltGrid (M k : ℕ) (loc : Fin k→I) (t : ℝ)
    (X : OrderedRationalRodArray I) : ℝ :=
  Real.exp (t*∑ j,∫s in (0:ℝ)..1,spin (orderedRationalRodGrid M X (loc j) s))

theorem orderedRationalSparseTiltGrid_finite (M k : ℕ) (loc : Fin k→I) (t : ℝ) :
    OrderedFiniteRationalObservable (orderedRationalSparseTiltGrid M k loc t) :=
  orderedFiniteRationalObservable_of_queries
    (fun j : Fin k×Fin (M+1)=>(loc j.1,orderedRationalMeshTime M j.2))
    (fun z=>Real.exp (t*∑ j : Fin k,∫s in (0:ℝ)..1,spin (z (j,halfOpenCircleCell M s))))

theorem orderedRationalSparseTiltGrid_error (M k : ℕ) (loc : Fin k→I) (t : ℝ)
    (p : I→ℝ→Bool) (S : Fin k→Finset ℝ)
    (hm : ∀ j,Measurable (p (loc j))) (hs : ∀ j,orderedWorldlineHasFiniteCuts (S j) (p (loc j)))
    (hj : ∀ j,OrderedFiniteJump (fun q=>spin (p (loc j) q))) :
    |orderedRationalSparseTiltGrid M k loc t (orderedWorldlineRationalRead p) -
        orderedRationalSparseTilt k loc t (orderedWorldlineRationalRead p)|≤
      (2*Real.exp (|t| * (k:ℝ))*|t| *(∑ j,((S j).card:ℝ)))/((M:ℝ)+1) := by
  let u (j : Fin k) := ∫s in (0:ℝ)..1,spin (orderedWorldlineGridHold M (p (loc j)) s)
  let v (j : Fin k) := ∫s in (0:ℝ)..1,spin (p (loc j) s)
  have he (j : Fin k) : |u j-v j|≤2*((S j).card:ℝ)/((M:ℝ)+1) := by
    have hInt (a : ℝ→Bool) (ha : Measurable a) :
        IntervalIntegrable (fun s=>spin (a s)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)]
      change Integrable _ halfOpenCircleVolume
      exact (integrable_const (1:ℝ)).mono'
        ((measurable_of_countable spin).comp ha).aestronglyMeasurable
        (ae_of_all _ (fun q=>by cases a q <;> norm_num [Real.norm_eq_abs,spin]))
    unfold u v
    rw [←intervalIntegral.integral_sub (hInt _ (orderedWorldline_gridHold_measurable M _)) (hInt _ (hm j))]
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    rw [intervalIntegral.integral_of_le (by norm_num),←integral_Ico_eq_integral_Ioc]
    exact orderedWorldline_gridHold_spinError M (S j) _ (hm j) (hs j)
  have hE (z : Fin k→ℝ) (hz : ∀ j,|z j|≤1) : t*(∑ j,z j)≤|t| * (k:ℝ) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using
      (Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun j _=>hz j)))
  have hDel : |t*(∑ j,u j)-t*(∑ j,v j)|≤
      |t| * (2*(∑ j,((S j).card:ℝ))/((M:ℝ)+1)) := by
    rw [←mul_sub,←Finset.sum_sub_distrib,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j,2*((S j).card:ℝ)/((M:ℝ)+1) := Finset.sum_le_sum (fun j _=>he j)
      _ = _ := by rw [Finset.mul_sum,Finset.sum_div]
  unfold orderedRationalSparseTiltGrid
  simp_rw [orderedRationalRodGrid_read]
  rw [orderedRationalSparseTilt_read k loc t p hj]
  refine (orderedReal_exp_sub_abs_le _ _ _
    (hE u (fun _=>orderedPhysicalSpinColumn_abs_le _))
    (hE v (fun _=>orderedPhysicalSpinColumn_abs_le _))).trans ?_
  calc
    _ ≤ Real.exp (|t| * (k:ℝ)) * (|t| * (2*(∑ j,((S j).card:ℝ))/((M:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left hDel (Real.exp_pos _).le
    _ = _ := by push_cast; ring

variable {V E H : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype E] [Fintype H]

def orderedRationalKernelGrid (M : ℕ) (loc : H→I) (g : ℝ≥0)
    (s d : E→V) (c : H→V) (K : ℝ) (T : OrderedRationalRodArray V→ℝ)
    (X : OrderedRationalRodArray I) : ℝ :=
  orderedWorldlineTiltMean (orderedUniformPoissonWorldline V g)
    (fun a=>orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath a)
      (fun j=>orderedRationalRodGrid M X (loc j)))
    (fun a=>T (orderedWorldlineRationalRead (orderedPoissonWorldlinePath a)))

theorem orderedRationalKernelGrid_finite (M : ℕ) (loc : H→I) (g : ℝ≥0)
    (s d : E→V) (c : H→V) (K : ℝ) (T : OrderedRationalRodArray V→ℝ) :
    OrderedFiniteRationalObservable (orderedRationalKernelGrid M loc g s d c K T) :=
  orderedFiniteRationalObservable_of_queries
    (fun j : H×Fin (M+1)=>(loc j.1,orderedRationalMeshTime M j.2))
    (fun z=>orderedWorldlineTiltMean (orderedUniformPoissonWorldline V g)
      (fun a=>orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath a)
        (fun j q=>z (j,halfOpenCircleCell M q)))
      (fun a=>T (orderedWorldlineRationalRead (orderedPoissonWorldlinePath a))))

theorem orderedRationalKernelGrid_error (M : ℕ) (loc : H→I) (g : ℝ≥0)
    (s d : E→V) (c : H→V) (K : ℝ) (T : OrderedRationalRodArray V→ℝ)
    (hT : Measurable T) (B : ℝ) (hB : 0≤B) (hTB : ∀ X,|T X|≤B)
    (p : I→ℝ→Bool) (S : H→Finset ℝ)
    (hm : ∀ j,Measurable (p (loc j))) (hs : ∀ j,orderedWorldlineHasFiniteCuts (S j) (p (loc j)))
    (hj : ∀ j,OrderedFiniteJump (fun q=>spin (p (loc j) q))) :
    let C := |K| *((Fintype.card E:ℝ)+(Fintype.card H:ℝ))
    |orderedRationalKernelGrid M loc g s d c K T (orderedWorldlineRationalRead p) -
      orderedActualRationalInteriorKernel g s d c K T
        (orderedWorldlineRationalRead (fun j=>p (loc j)))|≤
      (4*B*Real.exp (2*C)*|K| *(∑ j,((S j).card:ℝ)))/((M:ℝ)+1) := by
  dsimp only
  let C := |K| *((Fintype.card E:ℝ)+(Fintype.card H:ℝ))
  let q : H→ℝ→Bool := fun j=>p (loc j)
  let qM : H→ℝ→Bool := fun j=>orderedWorldlineGridHold M (q j)
  let U := OrderedPoissonWorldlineSample V
  let ν := orderedUniformPoissonWorldline V g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g)
  let L (a : U) := orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath a) qM
  let R (a : U) := orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath a) q
  let F (a : U) := T (orderedWorldlineRationalRead (orderedPoissonWorldlinePath a))
  have hL : Measurable L := (Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d c K qM
    (fun j=>orderedWorldline_gridHold_spinFiniteJump M (q j)))).measEnergy
  have hR : Measurable R :=
    (Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d c K q hj)).measEnergy
  have hF : Measurable F :=
    hT.comp (Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable z.1 (z.2.val:ℝ)))
  let D := |K| *(2*(∑ j,((S j).card:ℝ))/((M:ℝ)+1))
  have hD : 0≤D := by unfold D; positivity
  have hI (a : U) (j : H) (f : ℝ→Bool) (hf : Measurable f) :
      IntervalIntegrable (fun t=>spin (orderedPoissonWorldlinePath a (c j) t)*spin (f t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)]
    change Integrable _ halfOpenCircleVolume
    apply (integrable_const (1:ℝ)).mono'
    · exact (((measurable_of_countable spin).comp (orderedPoissonWorldlinePath_timeMeasurable a (c j))).mul
        ((measurable_of_countable spin).comp hf)).aestronglyMeasurable
    · exact ae_of_all _ (fun t=>by
        cases orderedPoissonWorldlinePath a (c j) t <;> cases f t <;> norm_num [Real.norm_eq_abs,spin])
  have hDel (a : U) : |L a-R a|≤D := by
    refine (orderedSignedEnergy_exterior_bound s d c K (orderedPoissonWorldlinePath a) qM q
      (fun j=>hI a j _ (orderedWorldline_gridHold_measurable _ _)) (fun j=>hI a j _ (hm j))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg K)
    calc
      _ ≤ ∑ j,2*((S j).card:ℝ)/((M:ℝ)+1) := by
        apply Finset.sum_le_sum
        intro j _
        unfold orderedExteriorSpinDistance
        rw [intervalIntegral.integral_of_le (by norm_num),←integral_Ico_eq_integral_Ioc]
        exact orderedWorldline_gridHold_spinError M (S j) _ (hm j) (hs j)
      _ = _ := by rw [Finset.mul_sum,Finset.sum_div]
  have hErr := orderedTiltMean_uniform_energy_error ν L R F hL hR hF B C D hB hD
    (fun a=>orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath a) qM)
    (fun a=>orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath a) q)
    (fun a=>hTB _) hDel
  unfold orderedRationalKernelGrid
  simp_rw [orderedRationalRodGrid_read]
  rw [orderedActualRationalInteriorKernel_read g s d c K T q hj]
  refine hErr.trans_eq ?_
  unfold D
  ring

end TFIMCKG
