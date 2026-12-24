module
public import TFIMCKG.OrderedSingletonPoissonMoment

/-! The two-cell projection of the actual marked count law applies to
arbitrary half-open intervals, not just mesh cells. The raw Poisson first
moment scales with interval length. Conditioning on true closure pays
its normalization once, without moving the observation clock. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Set Function
open scoped Classical NNReal ENNReal BigOperators

private theorem poissonIID_setCount_hasLaw {A : Type} [MeasurableSpace A]
    (r : ℝ≥0) (μ : Measure A) [IsProbabilityMeasure μ] (S : Set A) (hS : MeasurableSet S) :
    HasLaw
      (fun w : PoissonIIDMarks A =>
        (Finset.univ.filter (fun i : Fin w.1=>w.2 i∈S)).card)
      (poissonMeasure (r*(μ.real S).toNNReal)) (poissonIIDMarkLaw r μ) := by
  let m := (μ.real S).toNNReal
  let c (w : A) : Bool := if w∈S then true else false
  let p (i : Bool) : ℝ≥0 := if i then m else 1-m
  have hm : (m:ℝ)=μ.real S := Real.coe_toNNReal _ (by positivity)
  have hm₁ : m≤1 := by
    have hh : μ.real S≤1 := (measureReal_mono (subset_univ S)).trans_eq (by simp)
    have h : (m:ℝ)≤(1:ℝ) := hm.trans_le hh
    exact_mod_cast h
  have hc : Measurable c := Measurable.ite hS measurable_const measurable_const
  have hsum : ∑ i : Bool,p i=1 := by
    rw [Fintype.sum_bool]
    simp only [p,Bool.false_eq_true,ite_false,ite_true]
    simpa only [add_comm] using tsub_add_cancel_of_le hm₁
  have hpre : c ⁻¹' ({true}:Set Bool)=S := by ext w; simp [c]
  have hpre' : c ⁻¹' ({false}:Set Bool)=Sᶜ := by ext w; simp [c]
  have hp (j : Bool) : (μ.map c).real {j} = (p j:ℝ) := by
    rw [map_measureReal_apply hc (measurableSet_singleton j)]
    cases j
    · rw [hpre',measureReal_compl hS]
      simp [p,NNReal.coe_sub hm₁,hm]
    · rw [hpre]
      simp [p,hm]
  have hAll := poissonIIDMarkCounts_hasLaw r μ c hc p hsum hp
  have hEval : HasLaw (fun w : Bool→ℕ=>w true) (poissonMeasure (r*p true))
      (Measure.pi (fun i=>poissonMeasure (r*p i))) := by
    have h := measurePreserving_eval (fun i=>poissonMeasure (r*p i)) true
    exact ⟨h.measurable.aemeasurable,h.map_eq⟩
  have h := hEval.comp hAll
  have he : ((fun w : Bool→ℕ=>w true) ∘
      (fun z : PoissonIIDMarks A =>markAllocationCounts z.1 (c ∘ z.2))) =
      fun w : PoissonIIDMarks A =>(Finset.univ.filter (fun i : Fin w.1=>w.2 i∈S)).card := by
    funext w
    simp [Function.comp_apply,markAllocationCounts,c]
  rw [he] at h
  simpa [p,m] using h

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Subsingleton A]
variable [MeasurableSpace A] [MeasurableSingletonClass A]

def orderedWorldlineIntervalMarks (a b : ℝ) (w : OrderedPoissonWorldlineSample A) : ℕ :=
  (Finset.univ.filter (fun i : Fin w.2.1=>(w.2.2 i).2∈Ico a b)).card

theorem orderedSingletonPoissonRaw_intervalMarks_hasLaw (g : ℝ≥0) (a b : ℝ)
    (h₀ : 0≤a) (hab : a≤b) (h₁ : b≤1) :
    HasLaw (orderedWorldlineIntervalMarks (A:=A) a b) (poissonMeasure (g*(b-a).toNNReal))
      (orderedPoissonWorldlineRaw (orderedUniformPoissonRate A g) (orderedUniformPoissonTag A)) := by
  let p := orderedUniformPoissonTag A
  let m := (poissonTagLaw p).prod halfOpenCircleVolume
  let S : Set (A×ℝ) := Prod.snd ⁻¹' Ico a b
  have hS : MeasurableSet S := measurableSet_Ico.preimage measurable_snd
  let _ : IsProbabilityMeasure (poissonTagLaw p) := by
    constructor
    rw [poissonTagLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    exact_mod_cast orderedUniformPoissonTag_sum A
  have hm : m.real S=b-a := by
    have hsub : Ico a b ⊆ Ico (0:ℝ) 1 := fun t ht=>⟨h₀.trans ht.1,ht.2.trans_le h₁⟩
    have hh : m.map Prod.snd=halfOpenCircleVolume := by
      unfold m
      rw [Measure.map_snd_prod,measure_univ,one_smul]
    rw [←map_measureReal_apply measurable_snd measurableSet_Ico,hh,
      measureReal_def,halfOpenCircleVolume,Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr hsub,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hCard : Fintype.card A=1 := Fintype.card_eq_one_iff.mpr
    ⟨Classical.ofNonempty,fun _=>Subsingleton.elim _ _⟩
  have hrate : orderedUniformPoissonRate A g=g := by simp [orderedUniformPoissonRate,hCard]
  let r := orderedUniformPoissonRate A g
  let z := markedPoissonCircleLaw r p
  let _ : IsProbabilityMeasure z := by unfold z markedPoissonCircleLaw; infer_instance
  have hSet := poissonIID_setCount_hasLaw r m S hS
  have hSnd : HasLaw (Prod.snd : OrderedPoissonWorldlineSample A→PoissonIIDMarks (A×ℝ)) z
      (orderedPoissonWorldlineRaw r p) := by
    refine ⟨measurable_snd.aemeasurable,?_⟩
    unfold orderedPoissonWorldlineRaw
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  have h := hSet.comp hSnd
  have hfun : ((fun w : PoissonIIDMarks (A×ℝ) =>
      (Finset.univ.filter (fun i : Fin w.1=>w.2 i∈S)).card) ∘
        (Prod.snd : OrderedPoissonWorldlineSample A→PoissonIIDMarks (A×ℝ))) =
      orderedWorldlineIntervalMarks (A:=A) a b := by
    funext w
    simp only [Function.comp_apply,orderedWorldlineIntervalMarks,S,Set.mem_preimage]
  rw [hfun] at h
  rw [hm] at h
  change HasLaw (orderedWorldlineIntervalMarks (A:=A) a b) (poissonMeasure (g*(b-a).toNNReal))
    (orderedPoissonWorldlineRaw r p)
  simpa only [show r=g from hrate] using h

private theorem poisson_count_mean (r : ℝ≥0) :
    let N := fun n : ℕ=>(n:ℝ)
    Integrable N (poissonMeasure r) ∧ (∫ n,N n ∂poissonMeasure r)=(r:ℝ) := by
  intro N
  obtain ⟨hPower,_⟩ := poissonMeasure_powMoment r 2 (by norm_num)
  have hI : Integrable N (poissonMeasure r) := hPower.mono'
    (measurable_of_countable N).aestronglyMeasurable
    (ae_of_all _ fun n=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      change (n:ℝ)≤(2:ℝ)^n
      exact_mod_cast n.lt_two_pow_self.le)
  refine ⟨hI,?_⟩
  let u (n : ℕ) : ℝ := Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)
  let d (n : ℕ) : ℝ := u n*(n:ℝ)
  have hN := hasSum_integral_poissonMeasure hI
  have hU := hasSum_integral_poissonMeasure (r:=r) (integrable_const (1:ℝ))
  have hN' : HasSum d (∫ n,N n ∂poissonMeasure r) := by simpa [d,u,N,smul_eq_mul] using hN
  have hU' : HasSum u 1 := by simpa [u,smul_eq_mul] using hU
  have hStep (n : ℕ) : d (n+1)=(r:ℝ)*u n := by
    unfold d u
    rw [Nat.factorial_succ,Nat.cast_add,Nat.cast_one,Nat.cast_mul,pow_succ]
    have ha : (n:ℝ)+1≠0 := by positivity
    have hb : (n.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    field_simp [ha,hb] <;> push_cast <;> ring
  calc
    _ = ∑' n,d n := hN'.tsum_eq.symm
    _ = (r:ℝ) := by
      rw [hN'.summable.tsum_eq_zero_add]
      simp only [hStep,tsum_mul_left,hU'.tsum_eq,mul_one]
      simp [d]

theorem orderedSingletonPoissonReference_interval_firstMoment (g : ℝ≥0) (a b : ℝ)
    (h₀ : 0≤a) (hab : a≤b) (h₁ : b≤1) :
    let ν := orderedUniformPoissonWorldline A g
    let N := fun w : OrderedPoissonWorldlineSample A=>(orderedWorldlineIntervalMarks a b w:ℝ)
    Integrable N ν ∧ (∫ w,N w ∂ν)≤Real.exp (g:ℝ)*(g:ℝ)*(b-a) := by
  dsimp only
  let μ := orderedPoissonWorldlineRaw (orderedUniformPoissonRate A g) (orderedUniformPoissonTag A)
  let C := orderedPoissonWorldlineCloses (V:=A)
  let t := orderedWorldlineTotalMarks (A:=A)
  let n := orderedWorldlineIntervalMarks (A:=A) a b
  let N := fun w=>(n w:ℝ)
  let r := g*(b-a).toNNReal
  have ht := orderedSingletonPoissonRaw_count_hasLaw (A:=A) g
  have hLaw := orderedSingletonPoissonRaw_intervalMarks_hasLaw (A:=A) g a b h₀ hab h₁
  have hMap : μ.map n=poissonMeasure r := hLaw.map_eq
  have hN : Integrable N μ := by
    exact ((integrable_map_measure (measurable_of_countable (fun k : ℕ=>(k:ℝ))).aestronglyMeasurable
      hLaw.aemeasurable).mp (hMap ▸ (poisson_count_mean r).1))
  have hI : (∫ w,N w ∂μ)=(g:ℝ)*(b-a) := by
    have hh := integral_map hLaw.aemeasurable
      (measurable_of_countable (fun k : ℕ=>(k:ℝ))).aestronglyMeasurable (μ:=μ)
    rw [hMap,(poisson_count_mean r).2] at hh
    rw [←hh]
    simp [r,Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mp
    (by rw [ht.map_eq]; infer_instance)
  have hSub : t ⁻¹' ({0}:Set ℕ) ⊆ C := by
    intro w hw x
    have hw' : w.2.1=0 := hw
    simp [orderedWorldlinePrefixCount,hw']
  have hZero : μ.real (t ⁻¹' ({0}:Set ℕ))=Real.exp (-(g:ℝ)) := by
    rw [←map_measureReal_apply orderedWorldlineTotalMarks_measurable (measurableSet_singleton 0),
      ht.map_eq,poissonMeasure_real_singleton]
    simp
  have hC : Real.exp (-(g:ℝ))≤μ.real C := by
    rw [←hZero]
    exact measureReal_mono hSub
  have hCp : 0<μ.real C := (Real.exp_pos _).trans_le hC
  have hCn : μ C≠0 := fun h=>hCp.ne' (by simp [measureReal_def,h])
  refine ⟨hN.integrableOn.smul_measure (ENNReal.inv_ne_top.2 hCn),?_⟩
  have hInv : (μ.real C)⁻¹≤Real.exp (g:ℝ) := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos (-(g:ℝ))) hC
    simpa [one_div,←Real.exp_neg] using hh
  have hRest : (∫w in C,N w ∂μ)≤(g:ℝ)*(b-a) :=
    (setIntegral_le_integral hN (ae_of_all _ (fun w=>Nat.cast_nonneg (n w)))).trans_eq hI
  change (∫w,N w ∂((μ C)⁻¹ • μ.restrict C))≤_
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,←measureReal_def]
  calc
    _ ≤ Real.exp (g:ℝ)*((g:ℝ)*(b-a)) :=
      mul_le_mul hInv hRest (integral_nonneg (fun w=>Nat.cast_nonneg (n w))) (Real.exp_pos _).le
    _ = _ := by ring

end TFIMCKG
