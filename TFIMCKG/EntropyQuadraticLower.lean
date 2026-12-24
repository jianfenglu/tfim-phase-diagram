module

public import TFIMCKG.EntropyDissipation
public import TFIMCKG.GaussianSpectral

/-! # A quadratic lower bound for the exact finite-dimensional Umegaki entropy

The Hellinger bound on the scalar Klein defect, applied in *two different*
eigenbases, lower bounds Umegaki entropy by one quarter of the squared
Hilbert–Schmidt distance. No commutativity assumption is made.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators InnerProductSpace ComplexOrder

theorem scalar_Klein_sq_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) :
    (x-y)^2 ≤ 4*(x*(Real.log x-Real.log y)-x+y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos_of_pos hy) (Real.sqrt_pos_of_pos hx))
  rw [Real.log_div (Real.sqrt_pos_of_pos hy).ne' (Real.sqrt_pos_of_pos hx).ne',
    Real.log_sqrt hy.le, Real.log_sqrt hx.le] at h
  have h1 := mul_le_mul_of_nonneg_left h hx.le
  have hxy : x * (Real.sqrt y/Real.sqrt x) = Real.sqrt x*Real.sqrt y := by
    field_simp
    nlinarith [Real.sq_sqrt hx.le]
  rw [mul_sub, mul_sub, hxy, mul_one] at h1
  have hH : (Real.sqrt x - Real.sqrt y)^2 ≤ x*(Real.log x-Real.log y)-x+y := by
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  have hs : (Real.sqrt x + Real.sqrt y)^2 ≤ 4 := by
    have hh : Real.sqrt x + Real.sqrt y ≤ 2 := by linarith [Real.sqrt_le_one.mpr hx', Real.sqrt_le_one.mpr hy']
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y,
      mul_nonneg (show 0 ≤ Real.sqrt x + Real.sqrt y + 2 by positivity) (sub_nonneg.mpr hh)]
  have hprod : x-y = (Real.sqrt x-Real.sqrt y)*(Real.sqrt x+Real.sqrt y) := by
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  calc
    _ = (Real.sqrt x-Real.sqrt y)^2*(Real.sqrt x+Real.sqrt y)^2 := by rw [hprod, mul_pow]
    _ ≤ (Real.sqrt x-Real.sqrt y)^2*4 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ _ := by linarith

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem faithful_eigenvalue_le_one (ρ : FaithfulDensityMatrix n) (i : n) :
    ρ.posDef.isHermitian.eigenvalues i ≤ 1 := by
  have h := congrArg Complex.re ρ.posDef.isHermitian.trace_eq_sum_eigenvalues
  have hs : (∑ i, ρ.posDef.isHermitian.eigenvalues i) = 1 := by
    simpa [ρ.trace_one, Complex.re_sum] using h.symm
  rw [← hs]
  exact Finset.single_le_sum (fun j _ => (ρ.posDef.eigenvalues_pos j).le) (Finset.mem_univ _)

/-- Exact density matrices and the actual Hilbert–Schmidt vectorization. -/
theorem umegakiEntropy_HS_sq_lower (ρ σ : FaithfulDensityMatrix n) :
    ‖gaussianVectorizeEquiv n (ρ.matrix-σ.matrix)‖^2 ≤ 4*umegakiEntropy ρ σ := by
  let h := ρ.posDef.isHermitian
  let q := σ.posDef.isHermitian
  let x := h.eigenvalues
  let y := q.eigenvalues
  let w := eigenbasisOverlap h q
  have hxx := trace_cfc_mul_eq_sum_overlap h q (fun t => t^2) (1 : ℝ → ℝ)
  have hyy := trace_cfc_mul_eq_sum_overlap h q (1 : ℝ → ℝ) (fun t => t^2)
  have hxy := trace_cfc_mul_eq_sum_overlap h q id id
  rw [cfc_pow_id _ _ h.isSelfAdjoint, cfc_one (R := ℝ) (ha := q.isSelfAdjoint), mul_one] at hxx
  rw [cfc_one (R := ℝ) (ha := h.isSelfAdjoint), cfc_pow_id _ _ q.isSelfAdjoint, one_mul] at hyy
  rw [cfc_id ℝ ρ.matrix h.isSelfAdjoint, cfc_id ℝ σ.matrix q.isSelfAdjoint] at hxy
  simp only [Pi.one_apply, one_mul, mul_one, id_eq] at hxx hyy hxy
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), gaussianVectorize_inner, gaussianHSPairing,
    (h.sub q).eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm σ.matrix ρ.matrix,
    show (RCLike.re : ℂ → ℝ) = Complex.re from rfl, Complex.sub_re, Complex.sub_re, Complex.sub_re, ← pow_two, ← pow_two,
    hxx, hyy, hxy, umegakiEntropy_eq_sum_klein]
  change ((∑ i, ∑ j, x i^2 * w i j) - (∑ i, ∑ j, x i*y j*w i j)) -
    ((∑ i, ∑ j, x i*y j*w i j) - ∑ i, ∑ j, y j^2*w i j) ≤ _
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have ht := mul_le_mul_of_nonneg_right
    (scalar_Klein_sq_lower (ρ.posDef.eigenvalues_pos i) (σ.posDef.eigenvalues_pos j)
      (faithful_eigenvalue_le_one ρ i) (faithful_eigenvalue_le_one σ j)) (sq_nonneg _ : 0 ≤ w i j)
  change (x i-y j)^2 * w i j ≤ 4*(x i*(Real.log (x i)-Real.log (y j))-x i+y j)*w i j at ht
  change (x i^2*w i j-x i*y j*w i j)-(x i*y j*w i j-y j^2*w i j) ≤
    4*((x i*(Real.log (x i)-Real.log (y j))-x i+y j)*w i j)
  linarith only [ht]

end TFIMCKG
