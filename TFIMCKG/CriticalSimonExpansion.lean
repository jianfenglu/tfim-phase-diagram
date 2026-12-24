module
public import TFIMCKG.CriticalSimonWeighted
public import TFIMCKG.FiniteFKCorrelation
/-! High-temperature two-point expansion on the same finite labelled graph
as Edwards–Sokal, including parallel edges, loops, and zero couplings. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def simonChar (b : Bool) (x : SimonBit) : ℝ := if x = 0 then 1 else spin b

theorem simonChar_zero (b : Bool) : simonChar b 0 = 1 := by simp [simonChar]
theorem simonChar_one (b : Bool) : simonChar b 1 = spin b := by simp [simonChar,one_ne_zero]

theorem simonChar_add (b : Bool) (x y : SimonBit) :
    simonChar b (x+y) = simonChar b x * simonChar b y := by
  rcases simonBit_eq_zero_or_one x with h|h
  · subst x; rw [zero_add,simonChar_zero,one_mul]
  · subst x
    rcases simonBit_eq_zero_or_one y with h|h
    · subst y; rw [add_zero,simonChar_zero,mul_one]
    · subst y; rw [simonBit_add_self,simonChar_zero,simonChar_one]
      cases b <;> norm_num [spin]

theorem simonChar_sum {A : Type*} (s : Finset A) (b : Bool) (f : A → SimonBit) :
    simonChar b (∑ a ∈ s, f a) = ∏ a ∈ s, simonChar b (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [simonChar_zero]
  | insert a s h ih => rw [Finset.sum_insert h,Finset.prod_insert h,simonChar_add,ih]

private theorem simonChar_delta_product {V : Type*} [Fintype V] (a : V → Bool) (u : V) :
    (∏ v, simonChar (a v) (simonDelta u v)) = spin (a u) := by
  rw [Finset.prod_eq_single u]
  · simp [simonDelta,simonChar_one]
  · intro v _ hv; simp [simonDelta,hv.symm,simonChar_zero]
  · simp

theorem simonChar_pair_product {V : Type*} [Fintype V] (a : V → Bool) (u v : V) :
    (∏ x, simonChar (a x) (simonPair u v x)) = spin (a u) * spin (a v) := by
  simp only [simonPair,Pi.add_apply,simonChar_add,Finset.prod_mul_distrib,simonChar_delta_product]

theorem simonChar_flow_product {V E : Type*} [Fintype V] [Fintype E]
    (s d : E → V) (f : E → SimonBit) (a : V → Bool) :
    (∏ v, simonChar (a v) (simonFlow s d f v)) =
      ∏ e, if f e = 1 then spin (a (s e)) * spin (a (d e)) else 1 := by
  simp_rw [simonFlow,simonChar_sum]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro e _
  rcases simonBit_eq_zero_or_one (f e) with he|he
  · simp [he,simonChar_zero,zero_ne_one]
  · simp [he,simonChar_pair_product]

theorem simonChar_spin_sum {V : Type*} [Fintype V] (f : V → SimonBit) :
    (∑ a : V → Bool, ∏ v, simonChar (a v) (f v)) = if f = 0 then 2^Fintype.card V else 0 := by
  rw [← Fintype.prod_sum (fun v (b:Bool) => simonChar b (f v))]
  by_cases hp : f = 0
  · subst f
    simp [simonChar_zero]
  · rw [ite_eq_right hp]
    obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra! hn
      exact hp (funext hn)
    have he := (simonBit_eq_zero_or_one (f v)).resolve_left hv
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    rw [he,Fintype.sum_bool]
    norm_num [simonChar_one,spin]

private theorem simonEdge_exp (J : ℝ) (a b : Bool) :
    Real.exp (J * spin a * spin b) =
      Real.cosh J * (1 + (Real.tanh J * (spin a * spin b))) := by
  have h : Real.cosh J * Real.tanh J = Real.sinh J := by
    rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc, mul_div_cancel_left₀ _ (Real.cosh_pos _).ne']
  cases a <;> cases b
  · simp only [spin,Bool.false_eq_true,ite_false]
    rw [show J * (-1) * (-1) = J by ring, show (-1:ℝ)*(-1)=1 by norm_num, mul_one,
      mul_add,mul_one,h,Real.cosh_add_sinh]
  · simp only [spin,Bool.false_eq_true,ite_false,ite_true,mul_one]
    rw [show J * (-1) = -J by ring, show Real.tanh J * (-1) = -Real.tanh J by ring,
      mul_add,mul_one,mul_neg,h,← sub_eq_add_neg,Real.cosh_sub_sinh]
  · simp only [spin,Bool.false_eq_true,ite_false,ite_true,one_mul,mul_one]
    rw [show J * (-1) = -J by ring, show Real.tanh J * (-1) = -Real.tanh J by ring,
      mul_add,mul_one,mul_neg,h,← sub_eq_add_neg,Real.cosh_sub_sinh]
  · simp only [spin,ite_true,mul_one,mul_add,h,Real.cosh_add_sinh]

private theorem simon_sum_bit {f : SimonBit → ℝ} : ∑ b, f b = f 0 + f 1 := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (0:SimonBit))]
  have hset : (Finset.univ : Finset SimonBit).erase 0 = {1} := by
    ext a
    rcases simonBit_eq_zero_or_one a with ha|ha <;> simp [ha,zero_ne_one,one_ne_zero]
  rw [hset,Finset.sum_singleton]

private theorem simonSpinWeight_expansion {V E : Type*} [Fintype V] [Fintype E]
    (s d : E → V) (J : E → ℝ) (a : V → Bool) :
    fkSpinWeight s d J a =
      (∏ e, Real.cosh (J e)) * ∑ f : E → SimonBit,
        simonWeight (fun e => Real.tanh (J e)) f *
        ∏ v, simonChar (a v) (simonFlow s d f v) := by
  unfold fkSpinWeight
  simp_rw [simonEdge_exp]
  rw [Finset.prod_mul_distrib]
  congr 1
  let W (e : E) (b : SimonBit) := if b=1 then Real.tanh (J e) * (spin (a (s e))*spin (a (d e))) else 1
  have he (e : E) : 1 + Real.tanh (J e) * (spin (a (s e))*spin (a (d e))) = ∑ b, W e b := by
    rw [simon_sum_bit]
    simp [W,zero_ne_one]
  simp_rw [he]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [simonChar_flow_product, simonWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases hh : f e = 1 <;> simp [W,simonLocalWeight,hh]

def simonSourceSum {V E : Type*} [Fintype E] (s d : E → V) (w : E → ℝ)
    (p : V → SimonBit) : ℝ :=
  ∑ f : E → SimonBit, if simonFlow s d f = p then simonWeight w f else 0

theorem simonSpinWeight_sourceExpansion {V E : Type*} [Fintype V] [Fintype E]
    (s d : E → V) (J : E → ℝ) (p : V → SimonBit) :
    (∑ a : V → Bool, (∏ v, simonChar (a v) (p v)) * fkSpinWeight s d J a) =
      ((∏ e, Real.cosh (J e)) * 2^Fintype.card V) *
        simonSourceSum s d (fun e => Real.tanh (J e)) p := by
  simp_rw [simonSpinWeight_expansion]
  unfold simonSourceSum
  rw [Finset.mul_sum]
  conv_lhs =>
    enter [2,a]
    rw [← mul_assoc,mul_comm (∏ v, simonChar (a v) (p v)),mul_assoc,Finset.mul_sum]
  rw [← Finset.mul_sum,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  let T := ∏ e, Real.cosh (J e)
  let w := simonWeight (fun e => Real.tanh (J e)) f
  have hterm (a : V → Bool) : (∏ v, simonChar (a v) (p v)) *
      (w * ∏ v, simonChar (a v) (simonFlow s d f v)) =
      w * ∏ v, simonChar (a v) ((p + simonFlow s d f) v) := by
    simp only [Pi.add_apply,simonChar_add,Finset.prod_mul_distrib]
    ring
  conv_lhs =>
    change T * (∑ a : V → Bool, (∏ v, simonChar (a v) (p v)) *
      (w * ∏ v, simonChar (a v) (simonFlow s d f v)))
  simp_rw [hterm]
  rw [← Finset.mul_sum,simonChar_spin_sum]
  have he : p + simonFlow s d f = 0 ↔ simonFlow s d f = p := by
    constructor
    · intro h
      funext v
      have hv := congrFun h v
      change p v + simonFlow s d f v = 0 at hv
      have hz := add_left_cancel (show p v + simonFlow s d f v = p v + p v by
        rw [hv,simonBit_add_self])
      exact hz
    · intro h
      rw [h]
      funext v
      exact simonBit_add_self (p v)
  by_cases hp : simonFlow s d f = p
  · rw [ite_eq_left (he.mpr hp), ite_eq_left hp]
    dsimp only [T,w]
    ring
  · rw [ite_eq_right (mt he.mp hp), ite_eq_right hp, mul_zero,mul_zero,mul_zero]

theorem simonConnection_expansion {V E : Type*} [Fintype V] [Fintype E]
    (s d : E → V) (J : E → ℝ) (x y : V) :
    fkFreeAverage s d J (fun a => if fkIntrinsicConnected s d a x y then 1 else 0) =
      simonSourceSum s d (fun e => Real.tanh (J e)) (simonPair x y) /
        simonSourceSum s d (fun e => Real.tanh (J e)) 0 := by
  have hn := simonSpinWeight_sourceExpansion s d J (simonPair x y)
  have hd := simonSpinWeight_sourceExpansion s d J 0
  simp only [simonChar_pair_product] at hn
  simp only [Pi.zero_apply,simonChar_zero,Finset.prod_const_one,one_mul] at hd
  rw [← fkFreeSpin_twoPoint_eq_connection s d J x y,hn,hd]
  exact mul_div_mul_left _ _ (ne_of_gt (mul_pos
    (Finset.prod_pos (fun _ _ => Real.cosh_pos _)) (by positivity)))

end TFIMCKG
