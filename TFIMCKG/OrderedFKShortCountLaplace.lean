module
public import TFIMCKG.OrderedBlockArmMoments
public import TFIMCKG.OrderedFKFiniteAtomicLaw
public import TFIMCKG.OrderedBlockColorHolder

/-! The fixed parameter 1/4 is enough. From p0 = 3m/4, a single
residue class has exponential moment at most exp(-3m |S| /20);
after Hölder the threshold m |S|/2 retains exponent m |S|/(40d). -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators ENNReal

variable {Ω X I : Type*} [Fintype Ω]

def orderedFKCount (S : Finset X) (P : X→Ω→Prop) (w : Ω) : ℝ :=
  ((S.filter (fun x=>P x w)).card:ℝ)

theorem orderedFKCount_eq_indicator (S : Finset X) (P : X→Ω→Prop) (w : Ω) :
    orderedFKCount S P w=∑ x∈S,orderedArmFailureIndicator (P x w) := by
  unfold orderedFKCount orderedArmFailureIndicator
  rw [←Finset.sum_filter]
  simp [nsmul_eq_mul]

theorem orderedFKCount_exp_eq_prod (S : Finset X) (P : X→Ω→Prop) (ω : Ω) (t : ℝ) :
    Real.exp (-(t*orderedFKCount S P ω))=
      ∏ x∈S,((1-Real.exp (-t))*orderedArmFailureIndicator (¬P x ω)+Real.exp (-t)) := by
  rw [orderedFKCount_eq_indicator,Finset.mul_sum,←Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro x _
  by_cases h : P x ω <;> simp [h,orderedArmFailureIndicator]

theorem orderedFKQuarter_scalar (m : ℝ) (hm : 0≤m) (hm₁ : 3*m/4≤1) :
    (1-Real.exp (-(1:ℝ)/4))*(1-3*m/4)+Real.exp (-(1:ℝ)/4)≤Real.exp (-(3*m/20)) := by
  have hExp : Real.exp (-(1:ℝ)/4)≤4/5 := by
    rw [show -(1:ℝ)/4=-(1/4) by ring,Real.exp_neg]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := Real.add_one_le_exp (1/4:ℝ)
    linarith
  have hP : 0≤3*m/4 := by positivity
  have h := mul_le_mul_of_nonneg_left hExp hP
  have hE := Real.add_one_le_exp (-(3*m/20))
  nlinarith only [h,hE]

theorem orderedFKShortCount_class_laplace
    (w : Ω→ℝ) (hw : ∀ ω,0≤w ω) (P : X→Ω→Prop) (S : Finset X)
    (m : ℝ) (hm : 0≤m) (hm₁ : 3*m/4≤1)
    (hSep : ∀ T⊆S,orderedMeasuredEventMass w (fun ω=>∀ x∈T,¬P x ω)≤(1-3*m/4)^T.card) :
    (∑ ω,w ω*Real.exp (-(1/4:ℝ)*orderedFKCount S P ω))≤Real.exp (-(3*m/20)*(S.card:ℝ)) := by
  let a := Real.exp (-(1:ℝ)/4)
  let q := 1-3*m/4
  have ha : 0≤a := (Real.exp_pos _).le
  have ha₁ : a≤1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hq : 0≤q := by unfold q; linarith
  have hAll (T : Finset X) (hT : T⊆S) :
      (∑ ω,w ω*orderedArmFailureIndicator (∀ x∈T,¬P x ω))≤q^T.card := by
    apply le_trans _ (hSep T hT)
    unfold orderedMeasuredEventMass
    apply Finset.sum_le_sum
    intro ω _
    by_cases h : ∀ x∈T,¬P x ω
    · have hL : orderedArmFailureIndicator (∀ x∈T,¬P x ω)=1 := if_pos h
      exact le_of_eq ((congrArg (w ω * ·) hL).trans ((mul_one _).trans (if_pos h).symm))
    · have hL : orderedArmFailureIndicator (∀ x∈T,¬P x ω)=0 := if_neg h
      exact le_of_eq ((congrArg (w ω * ·) hL).trans ((mul_zero _).trans (if_neg h).symm))
  have hLap := orderedArmColor_laplace w hw (fun x ω=>¬P x ω) S a q ha ha₁ hq hAll
  calc
    _ = ∑ ω,w ω*(∏ x∈S,((1-a)*orderedArmFailureIndicator (¬P x ω)+a)) := by
      apply Finset.sum_congr rfl
      intro ω _
      congr 1
      simpa only [a,show -(1:ℝ)/4=-(1/4) by ring,neg_mul] using orderedFKCount_exp_eq_prod S P ω (1/4)
    _ ≤ ((1-a)*q+a)^S.card := hLap
    _ ≤ (Real.exp (-(3*m/20)))^S.card := by
      apply pow_le_pow_left₀ (by positivity)
      exact orderedFKQuarter_scalar m hm hm₁
    _ = _ := by rw [←Real.exp_nat_mul,mul_comm]

end TFIMCKG
