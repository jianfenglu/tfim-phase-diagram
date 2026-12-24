module
public import TFIMCKG.DisorderedSpinStationary
public import TFIMCKG.OrderedBernoulliCoupling
/-! Literal normalized one-site conditional probabilities and the
reversibility of the random-scan Gibbs heat-bath on the finite cube. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def disorderedSpinOffAgree (i : ι) (s t : SpinConfig ι) : Prop :=
  ∀ j, j≠i → s j=t j

def disorderedSpinConditional (W : SpinConfig ι→ℝ) (i : ι) (s : SpinConfig ι) : ℝ :=
  W (Function.update s i true)/(W (Function.update s i true)+W (Function.update s i false))

def disorderedSpinNormalized (W : SpinConfig ι→ℝ) (s : SpinConfig ι) : ℝ := W s / ∑ t,W t

theorem disorderedSpinNormalized_den_pos (W : SpinConfig ι→ℝ) (hW : ∀ s,0<W s) :
    0<∑ t,W t := Finset.sum_pos (fun s _=>hW s) Finset.univ_nonempty

theorem disorderedSpinNormalized_pos (W : SpinConfig ι→ℝ) (hW : ∀ s,0<W s)
    (s : SpinConfig ι) : 0<disorderedSpinNormalized W s :=
  div_pos (hW s) (disorderedSpinNormalized_den_pos W hW)

theorem disorderedSpinNormalized_law (W : SpinConfig ι→ℝ) (hW : ∀ s,0<W s) :
    disorderedFiniteLaw (disorderedSpinNormalized W) := by
  refine ⟨fun s=>(disorderedSpinNormalized_pos W hW s).le,?_⟩
  unfold disorderedSpinNormalized
  rw [←Finset.sum_div,div_self (disorderedSpinNormalized_den_pos W hW).ne']

theorem disorderedSpinConditional_interval (W : SpinConfig ι→ℝ) (hW : ∀ s,0<W s)
    (i : ι) (s : SpinConfig ι) :
    0<disorderedSpinConditional W i s ∧ disorderedSpinConditional W i s<1 := by
  unfold disorderedSpinConditional
  have hZ := add_pos (hW (Function.update s i true)) (hW (Function.update s i false))
  exact ⟨div_pos (hW _) hZ,(div_lt_one hZ).mpr (lt_add_of_pos_right _ (hW _))⟩

theorem disorderedSpin_update_eq_of_off {i : ι} {s t : SpinConfig ι}
    (h : disorderedSpinOffAgree i s t) (b : Bool) :
    Function.update s i b=Function.update t i b := by
  funext j
  by_cases hj : j=i
  · subst j; simp
  · simp [Function.update_of_ne hj,h j hj]

theorem disorderedSpin_update_target_iff (i : ι) (s t : SpinConfig ι) (b : Bool) :
    Function.update s i b=t ↔ disorderedSpinOffAgree i s t ∧ b=t i := by
  constructor
  · intro h
    refine ⟨fun j hj=>?_,?_⟩
    · have he := congrFun h j
      simpa only [Function.update_of_ne hj] using he
    · have he := congrFun h i
      simpa only [Function.update_self] using he
  · rintro ⟨h,rfl⟩
    rw [disorderedSpin_update_eq_of_off h]
    exact Function.update_eq_self i t

def disorderedSpinSiteKernel (W : SpinConfig ι→ℝ) (i : ι) (s t : SpinConfig ι) : ℝ :=
  ∑ b : Bool, if Function.update s i b=t then bernoulliBitMass (disorderedSpinConditional W i s) b else 0

theorem disorderedSpinSiteKernel_apply (W : SpinConfig ι→ℝ) (i : ι) (s t : SpinConfig ι) :
    disorderedSpinSiteKernel W i s t =
      if disorderedSpinOffAgree i s t then
        bernoulliBitMass (disorderedSpinConditional W i s) (t i) else 0 := by
  unfold disorderedSpinSiteKernel
  simp_rw [disorderedSpin_update_target_iff]
  by_cases h : disorderedSpinOffAgree i s t <;> simp [h]

theorem disorderedSpinSiteKernel_law (W : SpinConfig ι→ℝ) (hW : ∀ s,0<W s)
    (i : ι) (s : SpinConfig ι) :
    disorderedFiniteLaw (disorderedSpinSiteKernel W i s) := by
  have h := disorderedSpinConditional_interval W hW i s
  constructor
  · intro t
    rw [disorderedSpinSiteKernel_apply]
    by_cases he : disorderedSpinOffAgree i s t <;> cases ht : t i <;> simp [he,ht,bernoulliBitMass,h.1.le,h.2.le]
  · unfold disorderedSpinSiteKernel
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp [Fintype.sum_bool,bernoulliBitMass]

theorem disorderedSpin_bernoulli_cond_exact (W : SpinConfig ι→ℝ) (hW : ∀ s,0<W s)
    (i : ι) (s : SpinConfig ι) (b : Bool) :
    bernoulliBitMass (disorderedSpinConditional W i s) b =
      W (Function.update s i b)/(W (Function.update s i true)+W (Function.update s i false)) := by
  cases b
  · unfold bernoulliBitMass disorderedSpinConditional
    simp only [Bool.false_eq_true,ite_false]
    field_simp [(add_pos (hW (Function.update s i true)) (hW (Function.update s i false))).ne']
    ring
  · rfl

theorem disorderedSpinSiteKernel_reversible (W : SpinConfig ι→ℝ) (hW : ∀ s,0<W s)
    (i : ι) (s t : SpinConfig ι) :
    disorderedSpinNormalized W s * disorderedSpinSiteKernel W i s t =
      disorderedSpinNormalized W t * disorderedSpinSiteKernel W i t s := by
  have heq : disorderedSpinOffAgree i s t ↔ disorderedSpinOffAgree i t s :=
    ⟨fun h j hj=>(h j hj).symm,fun h j hj=>(h j hj).symm⟩
  rw [disorderedSpinSiteKernel_apply,disorderedSpinSiteKernel_apply,←heq]
  by_cases hh : disorderedSpinOffAgree i s t
  · rw [ite_eq_left hh,ite_eq_left hh]
    rw [disorderedSpin_bernoulli_cond_exact W hW,disorderedSpin_bernoulli_cond_exact W hW]
    have hS : Function.update s i (t i)=t := (disorderedSpin_update_target_iff _ _ _ _).mpr ⟨hh,rfl⟩
    have hT : Function.update t i (s i)=s := (disorderedSpin_update_target_iff _ _ _ _).mpr ⟨heq.mp hh,rfl⟩
    rw [hS,hT,disorderedSpin_update_eq_of_off hh true,disorderedSpin_update_eq_of_off hh false]
    unfold disorderedSpinNormalized
    ring
  · simp [hh]

def disorderedSpinHeatBath (W : SpinConfig ι→ℝ) (s t : SpinConfig ι) : ℝ :=
  (Fintype.card ι:ℝ)⁻¹*∑ i,disorderedSpinSiteKernel W i s t

theorem disorderedSpinHeatBath_law [Nonempty ι] (W : SpinConfig ι→ℝ)
    (hW : ∀ s,0<W s) : disorderedFiniteStochastic (disorderedSpinHeatBath W) := by
  intro s
  constructor
  · intro t
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _=>(disorderedSpinSiteKernel_law W hW i s).1 t)
  · unfold disorderedSpinHeatBath
    rw [←Finset.mul_sum,Finset.sum_comm]
    simp_rw [fun i => (disorderedSpinSiteKernel_law W hW i s).2]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ (by positivity)

theorem disorderedSpinHeatBath_reversible (W : SpinConfig ι→ℝ) (hW : ∀ s,0<W s)
    (s t : SpinConfig ι) :
    disorderedSpinNormalized W s*disorderedSpinHeatBath W s t =
      disorderedSpinNormalized W t*disorderedSpinHeatBath W t s := by
  unfold disorderedSpinHeatBath
  calc
    _ = (Fintype.card ι:ℝ)⁻¹ * ∑ i,disorderedSpinNormalized W s * disorderedSpinSiteKernel W i s t := by
      rw [←Finset.mul_sum]
      ring
    _ = (Fintype.card ι:ℝ)⁻¹ * ∑ i,disorderedSpinNormalized W t * disorderedSpinSiteKernel W i t s := by
      rw [show (∑ i, disorderedSpinNormalized W s * disorderedSpinSiteKernel W i s t) =
        ∑ i, disorderedSpinNormalized W t * disorderedSpinSiteKernel W i t s from
        Finset.sum_congr rfl (fun i _=>disorderedSpinSiteKernel_reversible W hW i s t)]
    _ = _ := by rw [←Finset.mul_sum]; ring

theorem disorderedSpinHeatBath_flip [Nonempty ι] (W : SpinConfig ι→ℝ) (hW : ∀ s,0<W s)
    (i : ι) (s : SpinConfig ι) : 0<disorderedSpinHeatBath W s (flip i s) := by
  have hp := disorderedSpinConditional_interval W hW i s
  have hOff : disorderedSpinOffAgree i s (flip i s) := fun j hj=>(flip_apply_ne hj s).symm
  have hOne : 0<disorderedSpinSiteKernel W i s (flip i s) := by
    rw [disorderedSpinSiteKernel_apply,ite_eq_left hOff]
    unfold bernoulliBitMass
    split_ifs <;> linarith only [hp.1,hp.2]
  unfold disorderedSpinHeatBath
  apply mul_pos (by positivity)
  exact hOne.trans_le (Finset.single_le_sum (f:=fun j=>disorderedSpinSiteKernel W j s (flip i s))
    (fun j _=>(disorderedSpinSiteKernel_law W hW j s).1 _) (Finset.mem_univ i))

end TFIMCKG
