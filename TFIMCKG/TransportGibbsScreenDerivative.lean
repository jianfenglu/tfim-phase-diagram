module
public import TFIMCKG.TransportGibbsScreen

/-! Exact normalized Gibbs-amplitude source in a fixed instantaneous eigenbasis. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator Interval BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem transportGibbsUnnormalizedDerivative_screen {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (V : Matrix n n ℂ) :
    transportGibbsUnnormalizedDerivative Q V =
    (-1/4 : ℝ) • (gibbsSourceScreen Q V * exp ((-1/2:ℝ) • Q) +
      exp ((-1/2:ℝ) • Q) * gibbsSourceScreen Q V) := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let x (i : n) := hQ.eigenvalues i
  let B := Uᴴ * V * U
  let d (t : ℝ) := Matrix.diagonal (fun i => (Real.exp (-(t*x i)/2) : ℂ))
  let e (i j : n) := bohrEntry hQ V i j
  let f (i j : n) (t : ℝ) : ℂ := ((-1/2 : ℝ)*Real.exp (-(t*x i+(1-t)*x j)/2) : ℝ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hexp (t : ℝ) : exp (t • ((-1/2:ℝ) • Q)) = U * d t * Uᴴ := by
    rw [smul_smul, ← Complex.coe_smul, exp_smul_spectral hQ]
    congr 3
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 1
    dsimp [x]
    ring_nf
  have hs (t : ℝ) :
      exp (t • ((-1/2:ℝ) • Q)) * ((-1/2:ℝ) • V) *
        exp ((1-t) • ((-1/2:ℝ) • Q)) =
        ∑ i, ∑ j, f i j t • e i j := by
    rw [hexp,hexp, Matrix.mul_smul, Matrix.smul_mul]
    have hmiddle :
        (U * d t * Uᴴ * V) * (U * d (1-t) * Uᴴ) =
          U * (d t * B * d (1-t)) * Uᴴ := by simp only [B,mul_assoc]
    rw [hmiddle]
    have hentry : (-1/2:ℝ) • (d t * B * d (1-t)) =
        Matrix.of (fun i j => f i j t * B i j) := by
      ext i j
      simp only [Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.of_apply,d,f]
      rw [← Complex.coe_smul, smul_eq_mul]
      rw [show -(t*x i+(1-t)*x j)/2 = -(t*x i)/2 + -((1-t)*x j)/2 by ring]
      rw [Real.exp_add]
      push_cast
      ring
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hentry, ← Matrix.sum_sum_single]
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    change U * Matrix.single i j (_ * B i j) * Uᴴ = _ • (U * Matrix.single i j (B i j) * Uᴴ)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul]
  have hf (i j : n) : Continuous (f i j) := by dsimp [f]; fun_prop
  unfold transportGibbsUnnormalizedDerivative
  simp_rw [hs]
  have hi (i : n) : IntervalIntegrable (fun s => ∑ j, f i j s • e i j) volume 0 1 :=
    (continuous_finsetSum _ (fun j _ => (hf i j).smul continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  have hcoef (i j : n) : (∫ s : ℝ in (0:ℝ)..1, f i j s) =
      ((-1/4:ℝ)* (Real.exp (-x i/2)+Real.exp (-x j/2))*gibbsSourceScalar (x i-x j) : ℝ) := by
    have h := gibbsSourceScalar_dividedDifference (x i) (x j)
    simp only [f,intervalIntegral.integral_ofReal,intervalIntegral.integral_const_mul,h]
    congr 1
    ring
  have hsum : (∑ i, ∫ s : ℝ in (0:ℝ)..1, ∑ j, f i j s • e i j) =
      ∑ i, ∑ j, (∫ s : ℝ in (0:ℝ)..1, f i j s) • e i j := by
    apply Finset.sum_congr rfl; intro i _
    have hi' (j : n) : IntervalIntegrable (fun s => f i j s • e i j) volume 0 1 :=
      ((hf i j).smul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum (fun j _ => hi' j)]
    simp_rw [intervalIntegral.integral_smul_const]
  rw [hsum]
  simp_rw [hcoef]
  rw [gibbsSourceScreen_eq_bohr hQ, ← one_smul ℝ ((-1/2:ℝ) • Q), hexp]
  let A := Matrix.of fun i j => (gibbsSourceScalar (x i-x j):ℂ)*B i j
  change _ = (-1/4:ℝ) • ((U*A*Uᴴ)*(U*d 1*Uᴴ)+(U*d 1*Uᴴ)*(U*A*Uᴴ))
  have hj (F G : Matrix n n ℂ) : (U*F*Uᴴ)*(U*G*Uᴴ)=U*(F*G)*Uᴴ := by
    simp only [mul_assoc]
    rw [← mul_assoc Uᴴ U, hU, one_mul]
  rw [hj,hj,← Matrix.add_mul,← Matrix.mul_add,← Matrix.smul_mul,← Matrix.mul_smul]
  have ham : (-1/4:ℝ) • (A*d 1+d 1*A) = Matrix.of (fun i j =>
      (((-1/4:ℝ)* (Real.exp (-x i/2)+Real.exp (-x j/2))*gibbsSourceScalar (x i-x j) : ℝ):ℂ)*B i j) := by
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.of_apply,A,d,one_mul]
    rw [← Complex.coe_smul,smul_eq_mul]
    push_cast
    ring
  rw [ham,← Matrix.sum_sum_single]
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change _ • (U * Matrix.single i j (B i j) * Uᴴ) = U * Matrix.single i j (_ * B i j) * Uᴴ
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul]

theorem transportGibbsAmplitude_path_hasDerivAt_screen [Nonempty n]
    (Q : ℝ → Matrix n n ℂ) (hQ : ∀ t, (Q t).IsHermitian)
    (V : Matrix n n ℂ) (s : ℝ) (h : HasDerivAt Q V s) :
    HasDerivAt (fun t => gibbsSqrt (Q t) (hQ t))
      ((-1/4 : ℝ) • (gibbsSourceScreen (Q s) V * gibbsSqrt (Q s) (hQ s) +
        gibbsSqrt (Q s) (hQ s) * gibbsSourceScreen (Q s) V) +
        (((gibbsState (Q s) (hQ s))*V).trace.re/2) • gibbsSqrt (Q s) (hQ s)) s := by
  have hd := transportGibbsAmplitude_path_hasDerivAt Q hQ V s h
  rw [transportGibbsUnnormalizedDerivative_screen (hQ s)] at hd
  let c := (Real.sqrt (partitionFunction (Q s)))⁻¹
  have he : gibbsSqrt (Q s) (hQ s) = c • exp ((-1/2:ℝ) • Q s) := by
    unfold gibbsSqrt gibbsWeight
    change _ = c • exp ((-1/2:ℝ) • Q s)
    rw [← neg_smul]
    congr 2
    ring_nf
  convert hd using 1
  congr 1
  conv_lhs => rw [he]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  exact smul_comm (-1/4:ℝ) c _


end TFIMCKG
