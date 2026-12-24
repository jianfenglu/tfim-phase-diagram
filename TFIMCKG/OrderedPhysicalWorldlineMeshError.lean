module
public import TFIMCKG.OrderedRationalSparseTilt
public import TFIMCKG.OrderedWorldlineLeftRational

/-! Literal left-grid error for physical finite jumps. Each bad cell
must contain at least one actual time cut, and has measure 1/(M+1). -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal BigOperators Topology Interval

theorem orderedRiemannCell_eq_interval_for_error (M : ℕ) (t : ℝ) (h : t ∈ Set.Ico (0:ℝ) 1)
    (j : Fin (M+1)) :
    halfOpenCircleCell M t = j ↔
      t ∈ Set.Ico ((j.val:ℝ)/((M:ℝ)+1)) (((j.val:ℝ)+1)/((M:ℝ)+1)) := by
  have hn : 0 < (M:ℝ)+1 := by positivity
  have hB := (fkTimeBin_bounds (show 0 < M+1 from Nat.succ_pos M) h.1 h.2)
  unfold halfOpenCircleCell
  rw [dite_eq_left h]
  have he : (⟨(fkTimeBin (M+1) t).toNat,by omega⟩ : Fin (M+1)) = j ↔
      fkTimeBin (M+1) t = (j.val:ℤ) := by
    rw [Fin.ext_iff]
    change (fkTimeBin (M+1) t).toNat = j.val ↔ fkTimeBin (M+1) t = (j.val:ℤ)
    omega
  rw [he]
  unfold fkTimeBin
  push_cast
  rw [show (⌊((M:ℝ)+1)*t⌋ : ℤ) = j.val ↔ (j.val:ℤ) ≤ ⌊((M:ℝ)+1)*t⌋ ∧
      ⌊((M:ℝ)+1)*t⌋ < (j.val:ℤ)+1 by omega,
      Int.le_floor,Int.floor_lt,Set.mem_Ico,div_le_iff₀ hn,lt_div_iff₀ hn]
  push_cast
  rw [mul_comm t]

def orderedWorldlineHasFiniteCuts (S : Finset ℝ) (p : ℝ→Bool) : Prop :=
  ∀ a b,0≤a→a≤b→b≤1→(∀ u∈S,¬(a≤u ∧ u<b))→p a=p b

def orderedWorldlineGridHold (M : ℕ) (p : ℝ→Bool) (t : ℝ) : Bool :=
  p (orderedWorldlineStepTime M (halfOpenCircleCell M t))

theorem orderedPoissonWorldline_cuts {V : Type} [DecidableEq V]
    (w : OrderedPoissonWorldlineSample V) (x : V) :
    orderedWorldlineHasFiniteCuts
      ((Finset.univ.filter (fun i : Fin w.2.1=>(w.2.2 i).1=x)).image (fun i=>(w.2.2 i).2))
      (orderedPoissonWorldlinePath w x) := by
  intro a b _ hab _ hEmpty
  have hcounts : orderedWorldlinePrefixCount w.2 x a=orderedWorldlinePrefixCount w.2 x b := by
    unfold orderedWorldlinePrefixCount
    apply Finset.sum_congr rfl
    intro i _
    have hiff : ((w.2.2 i).1=x ∧ (w.2.2 i).2<a) ↔
        ((w.2.2 i).1=x ∧ (w.2.2 i).2<b) := by
      constructor
      · exact fun h=>⟨h.1,h.2.trans_le hab⟩
      · rintro ⟨hx,ht⟩
        refine ⟨hx,lt_of_not_ge (fun hna=>?_ )⟩
        have hz : (w.2.2 i).2∈(Finset.univ.filter (fun i : Fin w.2.1=>(w.2.2 i).1=x)).image (fun i=>(w.2.2 i).2) :=
          Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
        exact hEmpty _ hz ⟨hna,ht⟩
    simp only [hiff]
  simp only [orderedPoissonWorldlinePath,hcounts]

theorem orderedWorldline_gridHold_mismatch (M : ℕ) (S : Finset ℝ) (p : ℝ→Bool)
    (hp : orderedWorldlineHasFiniteCuts S p) {t : ℝ} (ht : t∈Set.Ico (0:ℝ) 1)
    (h : orderedWorldlineGridHold M p t≠p t) :
    halfOpenCircleCell M t∈S.image (halfOpenCircleCell M) := by
  let i := halfOpenCircleCell M t
  let a := orderedWorldlineStepTime M i
  have hi := (orderedRiemannCell_eq_interval_for_error M t ht i).mp rfl
  have hN : 0<((M:ℝ)+1) := by positivity
  have ha : 0≤a := by unfold a orderedWorldlineStepTime; positivity
  have hat : a≤t := hi.1
  by_contra hbad
  apply h
  apply hp a t ha hat ht.2.le
  intro z hz hz'
  have hzIn : z∈Set.Ico (0:ℝ) 1 := ⟨ha.trans hz'.1,hz'.2.trans ht.2⟩
  have hzCell : halfOpenCircleCell M z=i :=
    (orderedRiemannCell_eq_interval_for_error M z hzIn i).mpr ⟨hz'.1,hz'.2.trans hi.2⟩
  exact hbad (Finset.mem_image.mpr ⟨z,hz,hzCell⟩)

theorem orderedWorldline_gridHold_measurable (M : ℕ) (p : ℝ→Bool) :
    Measurable (orderedWorldlineGridHold M p) :=
  (measurable_of_countable (fun i : Fin (M+1)=>p (orderedWorldlineStepTime M i))).comp
    (halfOpenCircleCell_measurable M)

theorem orderedWorldline_gridHold_spinError (M : ℕ) (S : Finset ℝ) (p : ℝ→Bool)
    (hm : Measurable p) (hp : orderedWorldlineHasFiniteCuts S p) :
    ∫ t, |spin (orderedWorldlineGridHold M p t)-spin (p t)| ∂halfOpenCircleVolume
      ≤ 2*(S.card:ℝ)/((M:ℝ)+1) := by
  let D := S.image (halfOpenCircleCell M)
  let F : Fin (M+1)→ℝ := fun i=>if i∈D then 2 else 0
  let Q := fun t=>|spin (orderedWorldlineGridHold M p t)-spin (p t)|
  let _ : IsFiniteMeasure (halfOpenCircleVolume.map (halfOpenCircleCell M)) := Measure.isFiniteMeasure_map _ _
  have hF : Integrable F (halfOpenCircleVolume.map (halfOpenCircleCell M)) := Integrable.of_finite
  have hZ := (hF.comp_measurable (halfOpenCircleCell_measurable M))
  have hQm : Measurable Q :=
    continuous_abs.measurable.comp
      (((measurable_of_countable spin).comp (orderedWorldline_gridHold_measurable M p)).sub
        ((measurable_of_countable spin).comp hm))
  have hQ : Integrable Q halfOpenCircleVolume := (integrable_const (2:ℝ)).mono'
    hQm.aestronglyMeasurable (ae_of_all _ (fun t=>by
      change ‖|spin (orderedWorldlineGridHold M p t)-spin (p t)|‖≤2
      rw [Real.norm_eq_abs,abs_abs]
      cases orderedWorldlineGridHold M p t <;> cases p t <;> norm_num [spin]))
  have hle : ∫ t,Q t ∂halfOpenCircleVolume≤∫ t,F (halfOpenCircleCell M t) ∂halfOpenCircleVolume := by
    apply integral_mono_ae hQ hZ
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ico] with t ht
    change Q t≤F (halfOpenCircleCell M t)
    by_cases he : orderedWorldlineGridHold M p t=p t
    · simp [Q,he,F]; split_ifs <;> norm_num
    · have hn : halfOpenCircleCell M t∈D := orderedWorldline_gridHold_mismatch M S p hp ht he
      simp only [Q,F,hn,if_true]
      cases orderedWorldlineGridHold M p t <;> cases p t <;> norm_num [spin]
  refine hle.trans ?_
  rw [← integral_map (halfOpenCircleCell_measurable M).aemeasurable hF.aestronglyMeasurable,
    integral_fintype hF]
  have he (i : Fin (M+1)) :
      (halfOpenCircleVolume.map (halfOpenCircleCell M)).real {i} • F i =
        (if i∈D then 2/((M:ℝ)+1) else 0) := by
    rw [halfOpenCircleCell_mass,smul_eq_mul]
    by_cases hi : i∈D <;> simp [F,hi,div_eq_mul_inv,mul_comm]
  simp_rw [he,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  have hCard : (D.card:ℝ)≤S.card := by exact_mod_cast Finset.card_image_le
  calc
    _ ≤ (S.card:ℝ)*(2/((M:ℝ)+1)) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by ring

theorem orderedPoissonWorldlinePath_timeMeasurable {V : Type} [DecidableEq V]
    (w : OrderedPoissonWorldlineSample V) (x : V) :
    Measurable (orderedPoissonWorldlinePath w x) := by
  have hPrefix : Measurable (fun t=>orderedWorldlinePrefixCount w.2 x t) := by
    unfold orderedWorldlinePrefixCount
    apply Finset.measurable_sum
    intro i _
    apply Measurable.ite
    · by_cases hx : (w.2.2 i).1=x
      · simp only [hx,true_and]
        change MeasurableSet (Set.Ioi (w.2.2 i).2)
        exact measurableSet_Ioi
      · simp [hx]
    · exact measurable_const
    · exact measurable_const
  unfold orderedPoissonWorldlinePath
  apply Measurable.ite
  · exact ((measurable_of_countable (fun a : ℕ=>a%2)).comp hPrefix) (measurableSet_singleton 0)
  · exact measurable_const
  · exact measurable_const

theorem orderedWorldline_gridHold_spinFiniteJump (M : ℕ) (p : ℝ→Bool) :
    OrderedFiniteJump (fun t=>spin (orderedWorldlineGridHold M p t)) := by
  let N := (M:ℝ)+1
  let S := (Finset.univ : Finset (Fin (M+2))).image (fun i=>(i.val:ℝ)/N)
  have hn : 0<N := by dsimp [N]; positivity
  have hv0 : (0:ℝ)∈S := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by simp⟩
  have hv1 : (1:ℝ)∈S := Finset.mem_image.mpr ⟨Fin.last (M+1),Finset.mem_univ _,by
    simp [N,(ne_of_gt hn)]⟩
  refine ⟨S,?_⟩
  intro t ht
  have ht0 : t≠0 := fun h=>ht (h.symm ▸ hv0)
  have ht1 : t≠1 := fun h=>ht (h.symm ▸ hv1)
  rcases lt_or_gt_of_ne ht0 with h₀|h₀
  · filter_upwards [Iio_mem_nhds h₀] with u hu
    have hu' : u∉Set.Ico (0:ℝ) 1 := fun h=>(not_le_of_gt hu) h.1
    have ht' : t∉Set.Ico (0:ℝ) 1 := fun h=>(not_le_of_gt h₀) h.1
    simp only [orderedWorldlineGridHold,halfOpenCircleCell,dite_eq_right hu',dite_eq_right ht']
  · rcases lt_or_gt_of_ne ht1 with h₁|h₁
    · let i := halfOpenCircleCell M t
      let a := (i.val:ℝ)/N
      let b := ((i.val:ℝ)+1)/N
      have hi := (orderedRiemannCell_eq_interval_for_error M t ⟨h₀.le,h₁⟩ i).mp rfl
      have ha : a∈S := Finset.mem_image.mpr ⟨i.castSucc,Finset.mem_univ _,rfl⟩
      have hat : a<t := lt_of_le_of_ne hi.1 (fun h=>ht (h ▸ ha))
      have hbt : t<b := hi.2
      have hl : 0≤a := div_nonneg (Nat.cast_nonneg _) hn.le
      have hr : b≤1 := (div_le_iff₀ hn).mpr (by
        dsimp [N]
        have hh : i.val≤M := Nat.le_of_lt_succ i.isLt
        simp only [one_mul]
        exact_mod_cast Nat.succ_le_succ hh)
      filter_upwards [Ioo_mem_nhds hat hbt] with u hu
      unfold orderedWorldlineGridHold
      rw [(orderedRiemannCell_eq_interval_for_error M u
        ⟨hl.trans hu.1.le,hu.2.trans_le hr⟩ i).mpr ⟨hu.1.le,hu.2⟩]
    · filter_upwards [Ioi_mem_nhds h₁] with u hu
      have hu' : u∉Set.Ico (0:ℝ) 1 := fun h=>(not_lt_of_ge hu.le) h.2
      have ht' : t∉Set.Ico (0:ℝ) 1 := fun h=>(not_lt_of_ge h₁.le) h.2
      simp only [orderedWorldlineGridHold,halfOpenCircleCell,dite_eq_right hu',dite_eq_right ht']

end TFIMCKG
