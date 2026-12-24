module
public import TFIMCKG.EntropyFinite
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Exact Duhamel susceptibility versus equal-time magnetic variance
Diagonalizing the faithful state expresses the two Kubo endpoints as spectral
powers at complementary exponents. Weighted AM–GM bounds the sandwich pointwise
by the equal-time trace; no commutation of the observable with the state is used.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The noncommutative finite-temperature Duhamel autocorrelation. -/
def duhamelMagneticDensity (σ : FaithfulDensityMatrix n) (M : Matrix n n ℂ) (u : ℝ) : ℝ :=
  (σ.matrix^(1-u) * M * σ.matrix^u * M).trace.re

/-- The unnormalized Duhamel correlation (before division by the site count). -/
def duhamelMagneticMoment (σ : FaithfulDensityMatrix n) (M : Matrix n n ℂ) : ℝ :=
  ∫ u in (0:ℝ)..1, duhamelMagneticDensity σ M u

private def spectralMagneticWeight (h : (A : Matrix n n ℂ).IsHermitian) (M : Matrix n n ℂ)
    (i j : n) : ℝ :=
  let U : Matrix n n ℂ := h.eigenvectorUnitary
  ‖(Uᴴ*M*U) i j‖^2

private theorem spectralMagneticTrace {A : Matrix n n ℂ} (h : A.IsHermitian)
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f A*M*cfc g A*M).trace.re = ∑ i, ∑ j,
      (f (h.eigenvalues i)*g (h.eigenvalues j))*spectralMagneticWeight h M i j := by
  let U : Matrix n n ℂ := h.eigenvectorUnitary
  let W := Uᴴ*M*U
  let F := Matrix.diagonal (fun i => (f (h.eigenvalues i):ℂ))
  let G := Matrix.diagonal (fun i => (g (h.eigenvalues i):ℂ))
  rw [h.cfc_eq f,h.cfc_eq g,Matrix.IsHermitian.cfc,Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply,Unitary.conjStarAlgAut_apply]
  change ((U*F*Uᴴ)*M*(U*G*Uᴴ)*M).trace.re = _
  have he : ((U*F*Uᴴ)*M*(U*G*Uᴴ)*M).trace = (F*W*G*Wᴴ).trace := by
    simp only [W,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hM.eq,mul_assoc]
    rw [Matrix.trace_mul_comm U]; simp only [mul_assoc]
  rw [he]
  change (∑ i, (F*W*G*Wᴴ) i i).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  dsimp only [F,G]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul,Matrix.conjTranspose_apply]
  change (((f (h.eigenvalues i):ℂ)*W i j)*(g (h.eigenvalues j):ℂ)* (starRingEnd ℂ) (W i j)).re =
    (f (h.eigenvalues i)*g (h.eigenvalues j))*‖W i j‖^2
  rw [mul_right_comm (f (h.eigenvalues i):ℂ),mul_assoc _ (W i j),Complex.mul_conj,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem duhamelMagneticDensity_spectral (σ : FaithfulDensityMatrix n)
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (u : ℝ) :
    duhamelMagneticDensity σ M u = ∑ i, ∑ j,
      (σ.posDef.isHermitian.eigenvalues i ^ (1-u) * σ.posDef.isHermitian.eigenvalues j ^ u) *
      spectralMagneticWeight σ.posDef.isHermitian M i j := by
  unfold duhamelMagneticDensity
  rw [CFC.rpow_eq_cfc_real σ.posDef.posSemidef.nonneg,CFC.rpow_eq_cfc_real σ.posDef.posSemidef.nonneg]
  exact spectralMagneticTrace σ.posDef.isHermitian hM _ _

theorem duhamelMagneticDensity_le_equalTime (σ : FaithfulDensityMatrix n) {M : Matrix n n ℂ}
    (hM : M.IsHermitian) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    duhamelMagneticDensity σ M u ≤ (σ.matrix * M^2).trace.re := by
  let h := σ.posDef.isHermitian
  let p := h.eigenvalues
  let w := spectralMagneticWeight h M
  let V := (σ.matrix * M^2).trace.re
  have h1 := spectralMagneticTrace h hM id (1 : ℝ → ℝ)
  have h2 := spectralMagneticTrace h hM (1 : ℝ → ℝ) id
  rw [cfc_id ℝ _ h.isSelfAdjoint,cfc_one (R := ℝ) _ h.isSelfAdjoint,mul_one,mul_assoc,← pow_two] at h1
  rw [cfc_id ℝ _ h.isSelfAdjoint,cfc_one (R := ℝ) _ h.isSelfAdjoint,one_mul,
    mul_assoc, Matrix.trace_mul_comm M (σ.matrix*M), mul_assoc,← pow_two] at h2
  simp only [id_eq,Pi.one_apply,one_mul,mul_one] at h1 h2
  rw [duhamelMagneticDensity_spectral σ hM]
  calc
    _ ≤ ∑ i, ∑ j, ((1-u)*p i+u*p j)*w i j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
        (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hu') hu
          (σ.posDef.eigenvalues_pos i).le (σ.posDef.eigenvalues_pos j).le (by ring))
        (sq_nonneg _)))
    _ = (1-u)*(∑ i, ∑ j, p i*w i j) + u*(∑ i, ∑ j, p j*w i j) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib,add_mul,mul_assoc]
    _ = V := by rw [← h1,← h2]; dsimp [V]; ring

theorem duhamelMagneticDensity_continuous (σ : FaithfulDensityMatrix n) {M : Matrix n n ℂ}
  (hM : M.IsHermitian) : Continuous (duhamelMagneticDensity σ M) := by
  have he := funext (duhamelMagneticDensity_spectral σ hM)
  rw [he]
  apply continuous_finsetSum; intro i _
  apply continuous_finsetSum; intro j _
  exact (((Real.continuous_const_rpow (σ.posDef.eigenvalues_pos i).ne').comp
    (continuous_const.sub continuous_id)).mul
    (Real.continuous_const_rpow (σ.posDef.eigenvalues_pos j).ne')).mul continuous_const

/-- Strict positivity is not a thermodynamic hypothesis: the faithful finite-
volume state gives a positive Duhamel moment for each nonzero Hermitian probe. -/
theorem duhamelMagneticMoment_pos (σ : FaithfulDensityMatrix n) {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (hM0 : M ≠ 0) : 0 < duhamelMagneticMoment σ M := by
  let U : Matrix n n ℂ := σ.posDef.isHermitian.eigenvectorUnitary
  let V := Uᴴ*M*U
  have hU : IsUnit U := (Unitary.toUnits σ.posDef.isHermitian.eigenvectorUnitary).isUnit
  have hU' : IsUnit Uᴴ := hU.star
  have hV : V ≠ 0 := fun hv => hM0 (hU'.mul_right_eq_zero.mp (hU.mul_left_eq_zero.mp hv))
  obtain ⟨i,j,hij⟩ : ∃ i j, V i j ≠ 0 := by
    by_contra! hx
    exact hV (Matrix.ext hx)
  apply intervalIntegral.intervalIntegral_pos_of_pos
    ((duhamelMagneticDensity_continuous σ hM).intervalIntegrable _ _) _ zero_lt_one
  intro t
  rw [duhamelMagneticDensity_spectral σ hM]
  let f (i j : n) := ((σ.posDef.isHermitian.eigenvalues i)^(1-t) *
      (σ.posDef.isHermitian.eigenvalues j)^t) * spectralMagneticWeight σ.posDef.isHermitian M i j
  have hn (i j : n) : 0 ≤ f i j := mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (σ.posDef.eigenvalues_pos i).le _)
    (Real.rpow_nonneg (σ.posDef.eigenvalues_pos j).le _)) (sq_nonneg _)
  have hp : 0 < f i j := mul_pos (mul_pos
    (Real.rpow_pos_of_pos (σ.posDef.eigenvalues_pos i) _)
    (Real.rpow_pos_of_pos (σ.posDef.eigenvalues_pos j) _)) (sq_pos_of_pos (norm_pos_iff.mpr hij))
  exact hp.trans_le ((Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => hn k l)) (Finset.mem_univ i)))

theorem duhamelMagneticMoment_le_equalTime (σ : FaithfulDensityMatrix n) {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : duhamelMagneticMoment σ M ≤ (σ.matrix * M^2).trace.re := by
  have hc := duhamelMagneticDensity_continuous σ hM
  calc
    _ ≤ ∫ _u in (0:ℝ)..1, (σ.matrix * M^2).trace.re :=
      intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _) intervalIntegrable_const
        (fun u hu => duhamelMagneticDensity_le_equalTime σ hM hu.1 hu.2)
    _ = _ := by simp
end TFIMCKG
