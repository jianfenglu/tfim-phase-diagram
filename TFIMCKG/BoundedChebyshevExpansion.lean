module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Topology.Algebra.Polynomial
/-! # Bounded Chebyshev coefficients for the critical sweep polynomial
A polynomial of degree at most m bounded by one on [-1,1] is a sum of
Chebyshev modes with individual real coefficients bounded by two. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators
open Polynomial Polynomial.Chebyshev Finset Real MeasureTheory

theorem bounded_chebyshev_expansion (Q : ℝ[X]) (m : ℕ) (hd : Q.natDegree≤m)
    (hb : ∀ t∈Set.Icc (-1:ℝ) 1, |Q.eval t|≤1) :
    ∃ c : ℕ → ℝ, Q=∑ j∈range (m+1),c j • T ℝ (j:ℤ) ∧ ∀ j∈range (m+1),|c j|≤2 := by
  have hm : Q ∈ degreeLT ℝ (m+1) := mem_degreeLT.mpr
    ((degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd))
  rw [←Sequence.span_degreeLT (chebyshevTSequence ℝ) (by simp),
    show Set.Iio (m+1) = range (m+1) by simp, Submodule.mem_span_image_finset_iff_exists_fun'] at hm
  obtain ⟨c,hc⟩ := hm
  have hrep : Q=∑ j∈range (m+1),c j • T ℝ (j:ℤ) := hc.symm
  refine ⟨c,hrep,?_⟩
  intro j hj
  let I := ∫ x, Q.eval x * (T ℝ (j:ℤ)).eval x ∂measureT
  have hI : |I| ≤ π := by
    dsimp only [I]
    rw [integral_measureT_eq_integral_cos]
    have hpt (θ : ℝ) : ‖Q.eval (cos θ)*(T ℝ (j:ℤ)).eval (cos θ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_mul,T_real_cos]
      exact (mul_le_mul_of_nonneg_right (hb _ ⟨neg_one_le_cos _,cos_le_one _⟩) (abs_nonneg _)).trans (by simpa using abs_cos_le_one _)
    simpa [Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=π) (C:=1) (fun θ _ => hpt θ)
  have hid : I = c j * (if j=0 then π else π/2) := by
    dsimp only [I]
    simp_rw [hrep,eval_finsetSum,eval_smul,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rw [MeasureTheory.integral_finsetSum]
    · simp_rw [MeasureTheory.integral_const_mul]
      rw [Finset.sum_eq_single_of_mem j hj]
      · by_cases hz : j=0
        · subst j; rw [Nat.cast_zero,integral_eval_T_real_mul_self_measureT_zero]; simp
        · simp [hz,integral_T_real_mul_self_measureT_of_ne_zero hz]
      · intro i _ hne; rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hne,mul_zero]
    · exact fun _ _ => integrable_measureT (by fun_prop)
  rw [hid,abs_mul] at hI
  by_cases hz : j=0
  · subst j; simp only [ite_true,abs_of_pos pi_pos] at hI
    apply (mul_le_mul_iff_left₀ pi_pos).mp
    linarith [pi_pos]
  · simp only [hz,ite_false,abs_of_pos (half_pos pi_pos)] at hI
    apply (mul_le_mul_iff_left₀ (half_pos pi_pos)).mp
    linarith [hI]
/-- Shifted modes in the original [0,1] sweep variable, with the normalization
at one carried by the sum of coefficients. -/
theorem bounded_shifted_chebyshev_expansion (P : ℝ[X]) (m : ℕ) (hd : P.natDegree≤m)
    (h1 : P.eval 1=1) (hb : ∀ t∈Set.Icc (0:ℝ) 1, |P.eval t|≤1) :
    ∃ c : ℕ→ℝ, P=∑j∈range (m+1),c j • (T ℝ (j:ℤ)).comp (C 2 * X-1) ∧
      (∑j∈range (m+1),c j)=1 ∧ ∀j∈range (m+1), |c j|≤2 := by
  let v : ℝ[X] := C (1/2:ℝ)*(X+1)
  let u : ℝ[X] := C 2*X-1
  have hvd : v.natDegree≤1 := (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (by simp))
  have hdeg : (P.comp v).natDegree≤m := natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hvd).trans (by simpa using hd))
  have hinv : v.comp u=X := by simp [v,u]; ring_nf; rw [←map_mul]; norm_num
  obtain ⟨c,hc,hbc⟩ := bounded_chebyshev_expansion (P.comp v) m hdeg (by
    intro t ht; rw [eval_comp]; apply hb; simp only [v,eval_mul,eval_C,eval_add,eval_X,eval_one]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  refine ⟨c,?_,?_,hbc⟩
  · have e := congrArg (fun q : ℝ[X] => q.comp u) hc
    simpa only [comp_assoc,hinv,comp_X,Polynomial.sum_comp,smul_comp] using e
  · have e := congrArg (eval 1) hc
    norm_num [v,eval_comp,eval_finsetSum,eval_smul,h1,smul_eq_mul] at e
    exact e.symm
end TFIMCKG
