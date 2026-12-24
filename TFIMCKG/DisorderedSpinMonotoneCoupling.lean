module
public import TFIMCKG.DisorderedSpinHeatBath
public import TFIMCKG.DisorderedFiniteProjection
/-! Exact finite monotone coupling of two Gibbs spin laws by a common
Bernoulli update, stationary law on the ordered carrier, and marginal
uniqueness. No appeal to Strassen or to asymptotic mixing is needed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def disorderedSpinOrdered (s t : SpinConfig ι) : Prop :=
  ∀ i, s i=true → t i=true

abbrev DisorderedSpinPair (ι : Type*) :=
  {z : SpinConfig ι×SpinConfig ι // disorderedSpinOrdered z.1 z.2}

private def disorderedSpinPairUpdate (z : DisorderedSpinPair ι) (i : ι)
    (c : Bool×Bool) : DisorderedSpinPair ι :=
  if h : c.1=true→c.2=true then
    ⟨(Function.update z.1.1 i c.1,Function.update z.1.2 i c.2),by
      intro j hj
      by_cases hji : j=i
      · subst j; exact by simpa using h (by simpa using hj)
      · change Function.update z.1.1 i c.1 j=true at hj
        change Function.update z.1.2 i c.2 j=true
        rw [Function.update_of_ne hji] at hj ⊢
        exact z.2 j hj⟩
  else z

section Couple

variable [Nonempty ι]
variable (Wlo Whi : SpinConfig ι→ℝ) (hlo : ∀ s,0<Wlo s) (hhi : ∀ s,0<Whi s)
variable (hOrder : ∀ (i : ι) (s t : SpinConfig ι), disorderedSpinOrdered s t →
    disorderedSpinConditional Wlo i s≤disorderedSpinConditional Whi i t)

private def disorderedSpinPairChoice (z : DisorderedSpinPair ι) (ic : ι×(Bool×Bool)) : ℝ :=
  (Fintype.card ι:ℝ)⁻¹ * commonBernoulliPairMass
    (disorderedSpinConditional Wlo ic.1 z.1.1) (disorderedSpinConditional Whi ic.1 z.1.2) ic.2

private def disorderedSpinPairKernel (z z' : DisorderedSpinPair ι) : ℝ :=
  disorderedChoicesKernel (disorderedSpinPairChoice Wlo Whi)
    (fun z ic=>disorderedSpinPairUpdate z ic.1 ic.2) z z'

include hlo hhi in
private theorem disorderedSpinPairChoice_law (z : DisorderedSpinPair ι) :
    disorderedFiniteLaw (disorderedSpinPairChoice Wlo Whi z) := by
  constructor
  · intro ic
    have hP := disorderedSpinConditional_interval Wlo hlo ic.1 z.1.1
    have hQ := disorderedSpinConditional_interval Whi hhi ic.1 z.1.2
    exact mul_nonneg (by positivity) (commonBernoulliPairMass_nonneg ⟨hP.1.le,hP.2.le⟩ ⟨hQ.1.le,hQ.2.le⟩ _)
  · unfold disorderedSpinPairChoice
    rw [Fintype.sum_prod_type]
    simp only [Prod.fst,Prod.snd,←Finset.mul_sum]
    have h (i : ι) : ∑ c : Bool×Bool, commonBernoulliPairMass
        (disorderedSpinConditional Wlo i z.1.1) (disorderedSpinConditional Whi i z.1.2) c=1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [commonBernoulliPairMass_marginal_left]
      simp [Fintype.sum_bool,bernoulliBitMass]
    simp_rw [h]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ (by positivity)

include hOrder in
private theorem disorderedSpinPairChoice_zero (z : DisorderedSpinPair ι) (i : ι)
    (c : Bool×Bool) (h : ¬(c.1=true→c.2=true)) :
    commonBernoulliPairMass (disorderedSpinConditional Wlo i z.1.1)
      (disorderedSpinConditional Whi i z.1.2) c=0 := by
  rcases c with ⟨c,d⟩
  cases c <;> cases d <;> simp at h ⊢
  unfold commonBernoulliPairMass
  exact max_eq_right (sub_nonpos.mpr (hOrder i z.1.1 z.1.2 z.2))

include hOrder in
private theorem disorderedSpinPairKernel_left (z : DisorderedSpinPair ι) (s : SpinConfig ι) :
    disorderedFiniteMarginal (disorderedSpinPairKernel Wlo Whi z) (fun a=>a.1.1) s =
      disorderedSpinHeatBath Wlo z.1.1 s := by
  unfold disorderedSpinPairKernel disorderedChoicesKernel
  rw [disorderedFiniteMarginal_comp]
  unfold disorderedFiniteMarginal disorderedSpinPairChoice disorderedSpinHeatBath disorderedSpinSiteKernel
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have h (b : Bool) :
      (if (disorderedSpinPairUpdate z i (a,b)).1.1=s then
        (Fintype.card ι:ℝ)⁻¹*commonBernoulliPairMass (disorderedSpinConditional Wlo i z.1.1)
          (disorderedSpinConditional Whi i z.1.2) (a,b) else 0) =
      if Function.update z.1.1 i a=s then
        (Fintype.card ι:ℝ)⁻¹*commonBernoulliPairMass (disorderedSpinConditional Wlo i z.1.1)
          (disorderedSpinConditional Whi i z.1.2) (a,b) else 0 := by
    by_cases hb : a=true→b=true
    · unfold disorderedSpinPairUpdate
      rw [dite_eq_left hb]
    · have hz := disorderedSpinPairChoice_zero Wlo Whi hOrder z i (a,b) hb
      simp [hz]
  simp only [Function.comp_apply,h]
  by_cases he : Function.update z.1.1 i a=s
  · simp only [ite_eq_left he,←Finset.mul_sum,commonBernoulliPairMass_marginal_left]
  · simp [he]

include hOrder in
private theorem disorderedSpinPairKernel_right (z : DisorderedSpinPair ι) (s : SpinConfig ι) :
    disorderedFiniteMarginal (disorderedSpinPairKernel Wlo Whi z) (fun a=>a.1.2) s =
      disorderedSpinHeatBath Whi z.1.2 s := by
  unfold disorderedSpinPairKernel disorderedChoicesKernel
  rw [disorderedFiniteMarginal_comp]
  unfold disorderedFiniteMarginal disorderedSpinPairChoice disorderedSpinHeatBath disorderedSpinSiteKernel
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have h (a : Bool) :
      (if (disorderedSpinPairUpdate z i (a,b)).1.2=s then
        (Fintype.card ι:ℝ)⁻¹*commonBernoulliPairMass (disorderedSpinConditional Wlo i z.1.1)
          (disorderedSpinConditional Whi i z.1.2) (a,b) else 0) =
      if Function.update z.1.2 i b=s then
        (Fintype.card ι:ℝ)⁻¹*commonBernoulliPairMass (disorderedSpinConditional Wlo i z.1.1)
          (disorderedSpinConditional Whi i z.1.2) (a,b) else 0 := by
    by_cases hb : a=true→b=true
    · unfold disorderedSpinPairUpdate
      rw [dite_eq_left hb]
    · have hz := disorderedSpinPairChoice_zero Wlo Whi hOrder z i (a,b) hb
      simp [hz]
  simp only [Function.comp_apply,h]
  by_cases he : Function.update z.1.2 i b=s
  · simp only [ite_eq_left he,←Finset.mul_sum,commonBernoulliPairMass_marginal_right]
  · simp [he]

include hlo hhi hOrder in
theorem disorderedSpin_monotone_coupling :
    ∃ π : DisorderedSpinPair ι→ℝ, disorderedFiniteLaw π ∧
      disorderedFiniteMarginal π (fun z=>z.1.1)=disorderedSpinNormalized Wlo ∧
      disorderedFiniteMarginal π (fun z=>z.1.2)=disorderedSpinNormalized Whi := by
  let J := disorderedSpinPairKernel Wlo Whi
  have hJ : disorderedFiniteStochastic J := fun z=>
    disorderedFiniteMarginal_law (disorderedSpinPairChoice_law Wlo Whi hlo hhi z) _
  letI : Nonempty (DisorderedSpinPair ι) := ⟨⟨(fun _=>false,fun _=>false),by simp [disorderedSpinOrdered]⟩⟩
  obtain ⟨π,hπ,hStat⟩ := disorderedFinite_stationary_exists J hJ
  refine ⟨π,hπ,?_ ,?_⟩
  · let F := fun z : DisorderedSpinPair ι=>z.1.1
    let P := disorderedSpinHeatBath Wlo
    let p := disorderedFiniteMarginal π F
    have h := disorderedFinitePush_marginal J P F (disorderedSpinPairKernel_left Wlo Whi hOrder) π
    rw [hStat] at h
    exact disorderedSpin_stationary_unique P (disorderedSpinHeatBath_law Wlo hlo) _ p
      (disorderedSpinNormalized_law Wlo hlo) (disorderedFiniteMarginal_law hπ F)
      (disorderedSpinNormalized_pos Wlo hlo) (disorderedSpinHeatBath_reversible Wlo hlo)
      (disorderedSpinHeatBath_flip Wlo hlo) h.symm
  · let F := fun z : DisorderedSpinPair ι=>z.1.2
    let P := disorderedSpinHeatBath Whi
    let p := disorderedFiniteMarginal π F
    have h := disorderedFinitePush_marginal J P F (disorderedSpinPairKernel_right Wlo Whi hOrder) π
    rw [hStat] at h
    exact disorderedSpin_stationary_unique P (disorderedSpinHeatBath_law Whi hhi) _ p
      (disorderedSpinNormalized_law Whi hhi) (disorderedFiniteMarginal_law hπ F)
      (disorderedSpinNormalized_pos Whi hhi) (disorderedSpinHeatBath_reversible Whi hhi)
      (disorderedSpinHeatBath_flip Whi hhi) h.symm

end Couple
end TFIMCKG
