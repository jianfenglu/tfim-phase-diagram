module
public import TFIMCKG.OrderedPoissonMoments
public import TFIMCKG.OrderedWorldlineTaggedEquivariance

/-! Finite first moment for the exact single-rod reference, including
the physical even-closure normalization. This sufficient bound does
not rely on computing the optimal conditioned Poisson mean. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter ProbabilityTheory
open scoped Classical NNReal ENNReal BigOperators

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Subsingleton A]
variable [MeasurableSpace A] [MeasurableSingletonClass A]

def orderedWorldlineTotalMarks (w : OrderedPoissonWorldlineSample A) : ℕ := w.2.1

theorem orderedWorldlineTotalMarks_measurable : Measurable (orderedWorldlineTotalMarks (A:=A)) :=
  measurable_poissonIIDTotal.comp measurable_snd

theorem orderedSingletonPoissonRaw_count_hasLaw (g : ℝ≥0) :
    HasLaw (orderedWorldlineTotalMarks (A:=A)) (poissonMeasure g)
      (orderedPoissonWorldlineRaw (orderedUniformPoissonRate A g) (orderedUniformPoissonTag A)) := by
  let p := orderedUniformPoissonTag A
  have hCard : Fintype.card A=1 := Fintype.card_eq_one_iff.mpr
    ⟨Classical.ofNonempty,fun _=>Subsingleton.elim _ _⟩
  let _ : IsProbabilityMeasure (poissonTagLaw p) := by
    constructor
    rw [poissonTagLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    exact_mod_cast orderedUniformPoissonTag_sum A
  let _ : IsProbabilityMeasure (markedPoissonCircleLaw (orderedUniformPoissonRate A g) p) := by
    unfold markedPoissonCircleLaw
    infer_instance
  have he : orderedUniformPoissonRate A g=g := by simp [orderedUniformPoissonRate,hCard]
  refine ⟨orderedWorldlineTotalMarks_measurable.aemeasurable,?_⟩
  change ((orderedFairWorldlineSigns A).prod (markedPoissonCircleLaw
    (orderedUniformPoissonRate A g) p)).map
    ((fun z : PoissonIIDMarks (A×ℝ)=>z.1)∘Prod.snd) = _
  rw [←Measure.map_map measurable_poissonIIDTotal measurable_snd,Measure.map_snd_prod,
    measure_univ,one_smul,he]
  exact (poissonIID_total_hasLaw g ((poissonTagLaw p).prod halfOpenCircleVolume)).map_eq

theorem orderedSingletonPoissonReference_count_firstMoment (g : ℝ≥0) :
    let ν := orderedUniformPoissonWorldline A g
    let N := fun w : OrderedPoissonWorldlineSample A => (orderedWorldlineTotalMarks w:ℝ)
    Integrable N ν ∧ (∫ w,N w ∂ν)≤Real.exp (2*(g:ℝ)) := by
  dsimp only
  let μ := orderedPoissonWorldlineRaw (orderedUniformPoissonRate A g) (orderedUniformPoissonTag A)
  let C := orderedPoissonWorldlineCloses (V:=A)
  let ν := orderedUniformPoissonWorldline A g
  let n := orderedWorldlineTotalMarks (A:=A)
  let N : OrderedPoissonWorldlineSample A→ℝ := fun w=>(n w:ℝ)
  let V : OrderedPoissonWorldlineSample A→ℝ := fun w=>(2:ℝ)^(n w)
  have hn : Measurable n := orderedWorldlineTotalMarks_measurable
  have hN : Measurable N := (measurable_of_countable (fun a : ℕ=>(a:ℝ))).comp hn
  have hMap : μ.map n=poissonMeasure g := (orderedSingletonPoissonRaw_count_hasLaw g).map_eq
  have hProb : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).mp (by rw [hMap]; infer_instance)
  let _ : IsProbabilityMeasure μ := hProb
  have hSub : n ⁻¹' ({0} : Set ℕ) ⊆ C := by
    intro w hw x
    have hw' : w.2.1=0 := hw
    simp [orderedWorldlinePrefixCount,hw']
  have hZero : μ.real (n ⁻¹' ({0} : Set ℕ))=Real.exp (-(g:ℝ)) := by
    rw [←map_measureReal_apply hn (measurableSet_singleton 0),hMap,poissonMeasure_real_singleton]
    simp
  have hC : Real.exp (-(g:ℝ))≤μ.real C := by
    rw [←hZero]
    exact measureReal_mono hSub
  have hCp : 0<μ.real C := (Real.exp_pos _).trans_le hC
  have hCn : μ C≠0 := fun h=>hCp.ne' (by simp [measureReal_def,h])
  have hM := poissonMeasure_powMoment g 2 (by norm_num)
  have hV : Integrable V μ := by
    have hh : Integrable (fun a : ℕ=>(2:ℝ)^a) (μ.map n) := hMap ▸ hM.1
    exact hh.comp_measurable hn
  have hVE : (∫ w,V w ∂μ)=Real.exp (g:ℝ) := by
    have hi := integral_map hn.aemeasurable
      (measurable_of_countable (fun a : ℕ=>(2:ℝ)^a)).aestronglyMeasurable
      (μ:=μ)
    rw [hMap] at hi
    calc
      _ = ∫a : ℕ,(2:ℝ)^a ∂poissonMeasure g := hi.symm
      _ = _ := by norm_num at hM; exact hM.2
  have hVν : Integrable V ν :=
    hV.integrableOn.smul_measure (ENNReal.inv_ne_top.2 hCn)
  have hNle (w) : N w≤V w := by unfold N V; exact_mod_cast (n w).lt_two_pow_self.le
  have hNν : Integrable N ν := hVν.mono' hN.aestronglyMeasurable (ae_of_all _ (fun w=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold N; positivity)]
    exact hNle w))
  have hInv : (μ.real C)⁻¹≤Real.exp (g:ℝ) := by
    have h := one_div_le_one_div_of_le (Real.exp_pos (-(g:ℝ))) hC
    simpa [one_div,←Real.exp_neg] using h
  have hRest : (∫w in C,V w ∂μ)≤Real.exp (g:ℝ) :=
    (setIntegral_le_integral hV (ae_of_all _ (fun w=>by unfold V; positivity))).trans_eq hVE
  refine ⟨hNν,(integral_mono hNν hVν hNle).trans ?_⟩
  change (∫ w,V w ∂((μ C)⁻¹ • μ.restrict C))≤_
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,←measureReal_def]
  calc
    _ ≤ Real.exp (g:ℝ)*Real.exp (g:ℝ) :=
      mul_le_mul hInv hRest (integral_nonneg (fun w=>by unfold V; positivity)) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

end TFIMCKG
