module
public import TFIMCKG.ExteriorProposalTail
public import TFIMCKG.ExteriorLocalAdGrowth
public import TFIMCKG.ModularTanhScreen

/-! Exponential proposal tails can use a fixed volume-independent
imaginary-time step for TFIM. The commutator series follows directly
from the real Bohr spectrum and converges in operator norm. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exteriorAd_pow_bohr {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (m : ℕ) :
    (exteriorAd Q^m) A=bohrMultiplier hQ (fun ω=>(ω:ℂ)^m) A := by
  induction m with
  | zero => simp [bohrMultiplier_one]
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,exteriorAd_apply,←bohrMultiplier_frequency_eq_comm hQ,ih,bohrMultiplier_comp]
    simp only [pow_succ']

theorem exterior_imaginary_hasSum {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (s : ℝ) :
    HasSum (fun m : ℕ => (s^m / (m.factorial:ℝ)) • (exteriorAd Q^m) A) (gaussianModularAt Q A s) := by
  let f (i j : n) := hQ.eigenvalues i-hQ.eigenvalues j
  let E (i j : n) := bohrEntry hQ A i j
  have hs (i j : n) : HasSum
      (fun m : ℕ => (((s*f i j)^m / (m.factorial:ℝ)):ℝ) • E i j)
      (Real.exp (s*f i j) • E i j) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (s*f i j)).smul_const _
  have hh : HasSum (fun m : ℕ => ∑ i, ∑ j, (((s*f i j)^m / (m.factorial:ℝ)):ℝ) • E i j)
      (∑ i, ∑ j, Real.exp (s*f i j) • E i j) := by
    exact hasSum_sum (fun i _=> hasSum_sum (fun j _=>hs i j))
  have h1 : (fun m : ℕ => (s^m / (m.factorial:ℝ)) • (exteriorAd Q^m) A) =
      (fun m : ℕ => ∑ i, ∑ j, (((s*f i j)^m / (m.factorial:ℝ)):ℝ) • E i j) := by
    funext m
    rw [exteriorAd_pow_bohr hQ,bohrMultiplier_eq_sum]
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ((s^m/(m.factorial:ℝ):ℝ):ℂ) • ((f i j : ℂ)^m • E i j)=
      (((s*f i j)^m/(m.factorial:ℝ):ℝ):ℂ) • E i j
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [h1,exterior_gaussianModularAt_bohr hQ,bohrMultiplier_eq_sum]
  exact hh

theorem exterior_tfim_imaginary_single_bound (L : ℕ) (b : Boundary) (K g s : ℝ)
    (x : Site L) (A : SpinCutMatrix (Site L)) (hA : A∈spinCutAlgebra ({x}:Set _))
    (hs : (10*max |K| |g|)*|s|≤1/2) :
    ‖gaussianModularAt (hamiltonian L b K g) A s‖≤2*‖A‖ := by
  let Q := hamiltonian L b K g
  let M := 10*max |K| |g|
  let F (m : ℕ) := (s^m / (m.factorial:ℝ)) • (exteriorAd Q^m) A
  let G (m : ℕ) := ((1/2:ℝ)^m)*‖A‖
  have hM : 0≤M := by dsimp [M]; positivity
  have hF (m : ℕ) : ‖F m‖≤G m := by
    have h := exterior_tfim_single_ad_growth L b K g m x A hA
    have hf : 0<(m.factorial:ℝ) := by exact_mod_cast m.factorial_pos
    have h0 : 0≤|s|^m / (m.factorial:ℝ) := by positivity
    have hP := pow_le_pow_left₀ (mul_nonneg hM (abs_nonneg s)) hs m
    unfold F G
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos hf]
    calc
      _≤(|s|^m / (m.factorial:ℝ))*(M^m*(m.factorial:ℝ)*‖A‖) := mul_le_mul_of_nonneg_left h h0
      _=(M*|s|)^m*‖A‖ := by rw [mul_pow];field_simp;ring
      _≤_ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
  have hG : Summable G :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_right _
  have hNF : Summable fun m => ‖F m‖ :=
    hG.of_nonneg_of_le (fun _=>norm_nonneg _) hF
  have hsum : HasSum F (gaussianModularAt Q A s) :=
    exterior_imaginary_hasSum (hamiltonian_isHermitian L b K g) A s
  rw [←hsum.tsum_eq]
  calc
    _ ≤ ∑'m,‖F m‖ := norm_tsum_le_tsum_norm hNF
    _ ≤ ∑'m,G m := hNF.tsum_le_tsum hF hG
    _ = _ := by rw [show (∑'m,G m)=(∑'m:ℕ,(1/2:ℝ)^m)*‖A‖ by simp [G,tsum_mul_right],
      tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)];norm_num

end TFIMCKG
