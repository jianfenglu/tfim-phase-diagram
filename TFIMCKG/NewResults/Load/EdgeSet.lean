module

public import TFIMCKG.NewResults.Local.Bias
public import TFIMCKG.NewResults.Skeleton.Delete

/-!
# Occupation of a prescribed set of bonds

Appendix J.2.4 and J.9.2, L4912 and L5375. Removing the prescribed
edges leaves a source partition on a smaller graph. Spin insertion
bounds that partition even for a source set of arbitrary size.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V)

theorem simonSourceSum_le_zero_source (J : E → ℝ) (p : V → SimonBit) :
    simonSourceSum s d (Real.tanh ∘ J) p ≤ simonSourceSum s d (Real.tanh ∘ J) 0 := by
  have hC : 0 < (∏ e, Real.cosh (J e)) * 2 ^ Fintype.card V :=
    mul_pos (Finset.prod_pos fun _ _ => Real.cosh_pos _) (by positivity)
  apply (mul_le_mul_iff_right₀ hC).mp
  simp only [Function.comp_def, ← simonSpinWeight_sourceExpansion]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [Pi.zero_apply,simonChar_zero,Finset.prod_const_one]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine (le_abs_self _).trans (le_of_eq ?_)
  simp only [Finset.abs_prod,abs_simonChar,Finset.prod_const_one]

theorem cycleMass_contains_le {J : E → ℝ} (hJ : 0 ≤ J) (I : Finset E) :
    orderedMeasuredEventMass (cycleMass s d J) (fun Q => ∀ e ∈ I, Q e = true) /
      (∑ Q, cycleMass s d J Q) ≤ ∏ e ∈ I, Real.tanh (J e) := by
  let D := {e | e ∉ I}
  let Jd := fun e => if e ∈ D then J e else 0
  have hd : 0 ≤ Jd := fun e => ite_nonneg (hJ e) le_rfl
  have hle : Jd ≤ J := fun e => by
    simp only [Jd]
    split
    · exact le_rfl
    exact hJ e
  have hn (e) : 0 ≤ Real.tanh (J e) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (hJ e)) (Real.cosh_pos _).le
  have he : (fun Q : E → Bool => ∀ e ∈ I, Q e = true) =
      (fun Q => ∀ e, e ∉ D → Q e = true) := by simp [D]
  have hw (X : E → Bool) (hx : ∀ e, X e = true ↔ e ∈ I) :
      simonWeight (Real.tanh ∘ J) (binaryBit ∘ X) = ∏ e ∈ I, Real.tanh (J e) := by
    rw [simonWeight,← Finset.prod_filter_of_ne (s := Finset.univ) (p := fun e => e ∈ I)]
    · rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
      exact Finset.prod_congr rfl fun e he => by simp [simonLocalWeight,(hx e).mpr he]
    · intro e _ hh
      by_contra h
      exact hh (by simp [simonLocalWeight,Bool.eq_false_iff.mpr (mt (hx e).mp h)])
  rw [div_le_iff₀ (sum_cycleMass_pos s d J),he,cycleMass_exterior_eq_source]
  rw [hw _ (by simp [D])]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun e _ => hn e)
  refine (simonSourceSum_le_zero_source s d _ _).trans ?_
  rw [← sum_cycleMass_eq_source]
  refine le_trans ?_ (Finset.sum_le_sum fun Q _ => cycleMass_mono s d hd hle Q)
  exact le_of_eq (congrArg (fun K => ∑ Q, cycleMass s d K Q) (by
    funext e; by_cases h : e ∈ I <;> simp [Jd,D,h]))

end TFIMCKG
