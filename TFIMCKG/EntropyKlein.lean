module

public import TFIMCKG.EntropyFinite

/-! Finite-matrix Klein inequality by spectral overlap, without assuming the
two reference matrices commute. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped BigOperators Matrix ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The squared modulus of the overlap of eigenvectors from two Hermitian matrices. -/
def eigenbasisOverlap {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i j : n) : ℝ :=
  ‖(((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hB.eigenvectorUnitary) i j)‖ ^ 2

/-- Product traces of arbitrary real spectral functions in two different eigenbases. -/
theorem trace_cfc_mul_eq_sum_overlap {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f A * cfc g B).trace.re =
      ∑ i, ∑ j, (f (hA.eigenvalues i) * g (hB.eigenvalues j)) * eigenbasisOverlap hA hB i j := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let V : Matrix n n ℂ := hB.eigenvectorUnitary
  let W := Uᴴ * V
  let F : Matrix n n ℂ := Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))
  let G : Matrix n n ℂ := Matrix.diagonal (fun j => (g (hB.eigenvalues j) : ℂ))
  rw [hA.cfc_eq f, hB.cfc_eq g, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
  change ((U * F * Uᴴ) * (V * G * Vᴴ)).trace.re = _
  have hcyc : ((U * F * Uᴴ) * (V * G * Vᴴ)).trace = (F * W * G * Wᴴ).trace := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
    rw [Matrix.trace_mul_comm U]
    simp only [mul_assoc]
  rw [hcyc]
  change (∑ i, (F * W * G * Wᴴ) i i).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [F, G]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  change (((f (hA.eigenvalues i) : ℂ) * W i j) * (g (hB.eigenvalues j) : ℂ) *
    (starRingEnd ℂ) (W i j)).re = (f (hA.eigenvalues i) * g (hB.eigenvalues j)) * ‖W i j‖ ^ 2
  rw [mul_right_comm (f (hA.eigenvalues i) : ℂ), mul_assoc _ (W i j), Complex.mul_conj,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem continuousOn_log_posDef {A : Matrix n n ℂ} (hA : A.PosDef) :
    ContinuousOn Real.log (spectrum ℝ A) := by
  intro x hx
  have hx0 : x ≠ 0 := fun h => spectrum.zero_notMem ℝ hA.isUnit (h ▸ hx)
  exact (Real.continuousAt_log hx0).continuousWithinAt

/-- Scalar Klein defect is nonnegative on the positive half-line. -/
theorem scalar_klein_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ x * (Real.log x - Real.log y) - x + y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hx.le
  have hxy : x * (y / x) = y := by field_simp
  simp only [mul_sub, hxy, mul_one] at hh
  nlinarith

/-- The finite normalized Umegaki entropy is exactly the sum of scalar Klein
defects with the overlap weights from the two faithful eigenbases. -/
theorem umegakiEntropy_eq_sum_klein (ρ σ : FaithfulDensityMatrix n) :
    umegakiEntropy ρ σ =
      ∑ i, ∑ j,
        let x := ρ.posDef.isHermitian.eigenvalues i
        let y := σ.posDef.isHermitian.eigenvalues j
        (x * (Real.log x - Real.log y) - x + y) *
          eigenbasisOverlap ρ.posDef.isHermitian σ.posDef.isHermitian i j := by
  let p := ρ.posDef.isHermitian
  let q := σ.posDef.isHermitian
  let x := p.eigenvalues
  let y := q.eigenvalues
  let w := eigenbasisOverlap p q
  have h₁ := trace_cfc_mul_eq_sum_overlap p q (fun t => t * Real.log t) (1 : ℝ → ℝ)
  rw [cfc_mul (fun t : ℝ => t) _ _ continuous_id.continuousOn (continuousOn_log_posDef ρ.posDef),
    cfc_id' ℝ ρ.matrix p.isSelfAdjoint, cfc_one (R := ℝ) (a := σ.matrix) (ha := q.isSelfAdjoint), mul_one] at h₁
  have h₂ := trace_cfc_mul_eq_sum_overlap p q (fun t => t) Real.log
  rw [cfc_id' ℝ ρ.matrix p.isSelfAdjoint] at h₂
  have h₃ := trace_cfc_mul_eq_sum_overlap p q (fun t => t) (1 : ℝ → ℝ)
  rw [cfc_id' ℝ ρ.matrix p.isSelfAdjoint, cfc_one (R := ℝ) (a := σ.matrix) (ha := q.isSelfAdjoint), mul_one] at h₃
  have h₄ := trace_cfc_mul_eq_sum_overlap p q (1 : ℝ → ℝ) (fun t => t)
  rw [cfc_one (R := ℝ) (a := ρ.matrix) (ha := p.isSelfAdjoint), cfc_id' ℝ σ.matrix q.isSelfAdjoint, one_mul] at h₄
  simp only [Pi.one_apply, mul_one, one_mul] at h₁ h₃ h₄
  have htrace : ρ.matrix.trace.re = σ.matrix.trace.re := by rw [ρ.trace_one, σ.trace_one]
  change (ρ.matrix * (cfc Real.log ρ.matrix - cfc Real.log σ.matrix)).trace.re =
    ∑ i, ∑ j, (x i * (Real.log (x i) - Real.log (y j)) - x i + y j) * w i j
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re]
  calc
    _ = (ρ.matrix * cfc Real.log ρ.matrix).trace.re -
      (ρ.matrix * cfc Real.log σ.matrix).trace.re - ρ.matrix.trace.re + σ.matrix.trace.re := by
        rw [htrace]
        ring
    _ = _ := by
      rw [h₁, h₂, h₃, h₄]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change x i * Real.log (x i) * w i j - x i * Real.log (y j) * w i j -
        x i * w i j + y j * w i j = _
      ring

/-- Finite-matrix Klein inequality for faithful normalized states. -/
theorem umegakiEntropy_nonneg (ρ σ : FaithfulDensityMatrix n) : 0 ≤ umegakiEntropy ρ σ := by
  rw [umegakiEntropy_eq_sum_klein]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (scalar_klein_nonneg (ρ.posDef.eigenvalues_pos i) (σ.posDef.eigenvalues_pos j))
    (sq_nonneg _)

/-- The scalar Klein defect is strictly positive unless its arguments agree. -/
theorem scalar_klein_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    0 < x * (Real.log x - Real.log y) - x + y := by
  have hd : y / x ≠ 1 := by
    intro h
    exact hxy (by linarith [(div_eq_iff hx.ne').mp h])
  have h := Real.log_lt_sub_one_of_pos (div_pos hy hx) hd
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hh := mul_lt_mul_of_pos_left h hx
  have hc : x * (y / x) = y := by field_simp
  simp only [mul_sub, hc, mul_one] at hh
  nlinarith

/-- Faithful relative entropy vanishes exactly when the two density matrices agree. -/
theorem umegakiEntropy_eq_zero_iff (ρ σ : FaithfulDensityMatrix n) :
    umegakiEntropy ρ σ = 0 ↔ ρ.matrix = σ.matrix := by
  constructor
  · intro hzero
    let p := ρ.posDef.isHermitian
    let q := σ.posDef.isHermitian
    let x := p.eigenvalues
    let y := q.eigenvalues
    let w := eigenbasisOverlap p q
    let d (a b : ℝ) := a * (Real.log a - Real.log b) - a + b
    rw [umegakiEntropy_eq_sum_klein] at hzero
    change ∑ i, ∑ j, d (x i) (y j) * w i j = 0 at hzero
    have hnn (i j : n) : 0 ≤ d (x i) (y j) * w i j :=
      mul_nonneg (scalar_klein_nonneg (ρ.posDef.eigenvalues_pos i) (σ.posDef.eigenvalues_pos j))
        (sq_nonneg _)
    have hcell (i j : n) : d (x i) (y j) * w i j = 0 := by
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => hnn i j))).mp hzero i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).mp hrow j (Finset.mem_univ j)
    have hsq (i j : n) : (x i - y j)^2 * w i j = 0 := by
      by_cases he : x i = y j
      · rw [he, sub_self, zero_pow (by decide), zero_mul]
      · have hp := scalar_klein_pos (ρ.posDef.eigenvalues_pos i) (σ.posDef.eigenvalues_pos j) he
        have hw : w i j = 0 := (mul_eq_zero.mp (hcell i j)).resolve_left hp.ne'
        rw [hw, mul_zero]
    have h₁ := trace_cfc_mul_eq_sum_overlap p q (fun t => t * t) (1 : ℝ → ℝ)
    rw [cfc_mul (fun t : ℝ => t) (fun t => t), cfc_id' ℝ ρ.matrix p.isSelfAdjoint,
      cfc_one (R := ℝ) (a := σ.matrix) (ha := q.isSelfAdjoint), mul_one] at h₁
    have h₂ := trace_cfc_mul_eq_sum_overlap p q (fun t => t) (fun t => t)
    rw [cfc_id' ℝ ρ.matrix p.isSelfAdjoint, cfc_id' ℝ σ.matrix q.isSelfAdjoint] at h₂
    have h₃ := trace_cfc_mul_eq_sum_overlap p q (1 : ℝ → ℝ) (fun t => t * t)
    rw [cfc_mul (fun t : ℝ => t) (fun t => t), cfc_id' ℝ σ.matrix q.isSelfAdjoint,
      cfc_one (R := ℝ) (a := ρ.matrix) (ha := p.isSelfAdjoint), one_mul] at h₃
    simp only [Pi.one_apply, mul_one, one_mul] at h₁ h₃
    let M := ρ.matrix - σ.matrix
    have hre : (M * M).trace.re = 0 := by
      calc
        _ = (ρ.matrix * ρ.matrix).trace.re - (ρ.matrix * σ.matrix).trace.re -
            (ρ.matrix * σ.matrix).trace.re + (σ.matrix * σ.matrix).trace.re := by
          dsimp only [M]
          simp only [mul_sub, sub_mul, Matrix.trace_sub, Complex.sub_re,
            Matrix.trace_mul_comm σ.matrix ρ.matrix]
          ring
        _ = ∑ i, ∑ j, (x i - y j)^2 * w i j := by
          rw [h₁, h₂, h₃]
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          change x i * x i * w i j - x i * y j * w i j - x i * y j * w i j +
            y j * y j * w i j = _
          ring
        _ = 0 := by simp only [hsq, Finset.sum_const_zero]
    have hM : M.IsHermitian := p.sub q
    have hMtrace : (((M * M).trace.re : ℝ) : ℂ) = (M * M).trace := by
      apply Complex.conj_eq_iff_re.mp
      change star (M * M).trace = (M * M).trace
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq]
    have hz : (Mᴴ * M).trace = 0 := by rw [hM.eq, ← hMtrace, hre, Complex.ofReal_zero]
    exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz)
  · intro he
    have hrs : ρ = σ := by
      cases ρ
      cases σ
      cases he
      rfl
    rw [hrs, umegakiEntropy_self]

end TFIMCKG
