module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.GaussianLocalParent
import TFIMCKG.ExteriorPositiveParts
import TFIMCKG.ExteriorHeatTestScalars
import TFIMCKG.ExteriorTiltedRegisterGapBridge
import TFIMCKG.ExteriorTiltedVectorApprox

/-! A positive-test reduction for Appendix L.2.7 and L.4. Instead of
selecting a single large sign part, pair all four parts with one centered
unit vector and sum. This changes only the absolute constant. -/

public section

namespace TFIMCKG
open scoped InnerProductSpace Matrix ComplexOrder

/-- The least positive rate has a centered unit eigenvector. -/
theorem tfim_gap_unit_vector (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L) :
    ∃ v, ‖v‖ = 1 ∧ inner ℂ (tfimGaussianGibbsVector L b K g) v = 0 ∧
      -(inner ℂ v (tfimGaussianVectorGenerator L b K g v)).re =
        tfimGaussianKMSGap L b K g := by
  let T := tfimGaussianVectorGenerator L b K g
  let u := tfimGaussianGibbsVector L b K g
  let δ := tfimGaussianKMSGap L b K g
  obtain ⟨hδ, hev, _⟩ := tfimGaussianKMSGap_characterization L b K g hL
  obtain ⟨x, hx, hx₀⟩ := hev.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hx
  let v := (‖x‖⁻¹ : ℂ) • x
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, norm_ne_zero_iff.mpr hx₀]
  have ht : T v = ((-δ : ℝ) : ℂ) • v := by
    unfold T v
    rw [map_smul, hx, smul_comm]
  have hu : T u = 0 := by
    change gaussianVectorGenerator _ (pauliProposals L) (gaussianVectorizeEquiv _
      (gibbsSqrt _ (hamiltonian_isHermitian L b K g))) = 0
    rw [gaussianVectorGenerator_vec, gaussianDoubledGenerator_gibbsSqrt _ _
      (pauliProposals_isHermitian L), map_zero]
  have hsym : T.IsSymmetric :=
    gaussianVectorGenerator_isSymmetric _ _ (pauliProposals_isHermitian L)
  refine ⟨v, hv, ?_, ?_⟩
  · have hh := hsym u v
    rw [hu, ht, inner_zero_left, inner_smul_right] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hδ.ne'))
  · change -(inner ℂ v (T v)).re = δ
    rw [ht, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    simp

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

private theorem subunit_rpow {w q s : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1)
    (hq : 0 ≤ q) (hs : 2*s ≤ 1) :
    w * q^s ≤ (w^2*q)^s := by
  have hw' : w ≤ w ^ (2*s) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hw hw₁ hs
  rw [Real.mul_rpow (sq_nonneg _) hq, ← Real.rpow_two, ← Real.rpow_mul hw.le]
  exact mul_le_mul_of_nonneg_right hw' (Real.rpow_nonneg hq _)

private theorem paired_positive_bound {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ i, (p i).IsHermitian)
    (u v : EuclideanSpace ℂ (n × n)) (hv : ‖v‖ = 1) (hu : inner ℂ u v = 0)
    {s M δ : ℝ} (hδ : 0 ≤ δ) (hs' : 2*s ≤ 1) (hM : 0 ≤ M)
    (h : ∀ Y : Matrix n n ℂ, Y.PosSemidef → ‖gaussianVectorizeEquiv n Y‖ = 1 →
      ∃ z : ℂ, ‖gaussianVectorizeEquiv n Y - z • u‖ ≤ δ + M * (gaussianParentForm Q p Y)^s)
    (X : Matrix n n ℂ) (hX : X.PosSemidef) (hn : ‖gaussianVectorizeEquiv n X‖ ≤ 1) :
    ‖inner ℂ (gaussianVectorizeEquiv n X) v‖ ≤ δ + M * (gaussianParentForm Q p X)^s := by
  let w := ‖gaussianVectorizeEquiv n X‖
  rcases (norm_nonneg (gaussianVectorizeEquiv n X)).eq_or_lt with h0 | hw
  · rw [norm_eq_zero.mp h0.symm, inner_zero_left, norm_zero]
    exact add_nonneg hδ (mul_nonneg hM (Real.rpow_nonneg (gaussianParentForm_nonneg ..) _))
  let U : Matrix n n ℂ := ((w⁻¹ : ℝ) : ℂ) • X
  have hU : U.PosSemidef := hX.smul (by exact_mod_cast inv_nonneg.mpr hw.le)
  have hnU : ‖gaussianVectorizeEquiv n U‖ = 1 := by
    unfold U
    rw [map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
    exact inv_mul_cancel₀ hw.ne'
  obtain ⟨z, hz⟩ := h U hU hnU
  have hu' := norm_inner_le_norm (𝕜 := ℂ) (gaussianVectorizeEquiv n U - z • u) v
  rw [inner_sub_left, inner_smul_left, hu, mul_zero, sub_zero, hv, mul_one] at hu'
  have hq := gaussianParentForm_nonneg Q p U
  have hscale : w^2 * gaussianParentForm Q p U = gaussianParentForm Q p X := by
    unfold U
    rw [exterior_parent_energy_smul hQ p hp, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hw.ne',
      one_pow, one_mul]
  have hx : (w : ℂ) • U = X := by
    unfold U
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hw.ne', Complex.ofReal_one, one_smul]
  calc
    _ = w * ‖inner ℂ (gaussianVectorizeEquiv n U) v‖ := by
      conv_lhs => rw [← hx, map_smul, inner_smul_left, norm_mul, RCLike.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg hw.le]
    _ ≤ w * (δ + M * (gaussianParentForm Q p U)^s) :=
      mul_le_mul_of_nonneg_left (hu'.trans hz) hw.le
    _ = w*δ + M * (w * (gaussianParentForm Q p U)^s) := by ring
    _ ≤ δ + M * (w^2 * gaussianParentForm Q p U)^s :=
      add_le_add (mul_le_of_le_one_left hδ hn)
        (mul_le_mul_of_nonneg_left (subunit_rpow hw hn hq hs') hM)
    _ = _ := by rw [hscale]

/-- A uniform additive error in the positive test is multiplied by at most
four on passing to the gap eigenvector. This allows the tail in (L.13). -/
theorem tfim_gap_from_positive_distance_add (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L)
    {s M δ : ℝ} (hs : 0 < s) (hs' : 2*s ≤ 1) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
      ∃ z : ℂ, ‖gaussianVectorizeEquiv _ Y - z • tfimGaussianGibbsVector L b K g‖ ≤
        δ + M * (gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y)^s) :
    1 ≤ 4 * (δ + M * (tfimGaussianKMSGap L b K g)^s) := by
  obtain ⟨v, hv, hu, he⟩ := tfim_gap_unit_vector L b K g hL
  let V := gaussianVectorizeEquiv (SpinConfig (Site L))
  let Y := V.symm v
  have hY : V Y = v := V.apply_symm_apply _
  let Q := hamiltonian L b K g
  let p := pauliProposals L
  have hQ := hamiltonian_isHermitian L b K g
  have hp := pauliProposals_isHermitian L
  let q := gaussianParentForm Q p
  have hq : q Y = tfimGaussianKMSGap L b K g := by
    rw [show q Y = -(inner ℂ (V Y) (tfimGaussianVectorGenerator L b K g (V Y))).re from
      (exterior_tilt_vector_parent_energy hQ p hp Y).symm, hY, he]
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hy, hn, he'⟩ :=
    exterior_doubled_four_positive_parts hQ p hp Y
  have hsum : ‖V A‖^2 + ‖V B‖^2 + ‖V C‖^2 + ‖V D‖^2 = 1 := by
    rw [← exterior_gaussianVec_norm_eq_HS, ← exterior_gaussianVec_norm_eq_HS,
      ← exterior_gaussianVec_norm_eq_HS, ← exterior_gaussianVec_norm_eq_HS,
      ← exterior_gaussianVec_norm_eq_HS] at hn
    exact hn.trans (by change ‖V Y‖^2 = 1; rw [hY, hv, one_pow])
  have hE : q A + q B + q C + q D ≤ tfimGaussianKMSGap L b K g := he'.trans_eq hq
  have hh (X) (hX : X.PosSemidef) (h₁ : ‖V X‖ ≤ 1)
      (h₂ : q X ≤ tfimGaussianKMSGap L b K g) :
      ‖inner ℂ (V X) v‖ ≤ δ + M * (tfimGaussianKMSGap L b K g)^s :=
    (paired_positive_bound hQ p hp _ v hv hu hδ hs' hM h X hX h₁).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (gaussianParentForm_nonneg ..) h₂ hs.le) hM) δ)
  have hq₀ (X) : 0 ≤ q X := gaussianParentForm_nonneg ..
  have hA' := hh A hA (by nlinarith [sq_nonneg ‖V B‖, sq_nonneg ‖V C‖, sq_nonneg ‖V D‖])
    (by linarith only [hE, hq₀ B, hq₀ C, hq₀ D])
  have hB' := hh B hB (by nlinarith [sq_nonneg ‖V A‖, sq_nonneg ‖V C‖, sq_nonneg ‖V D‖])
    (by linarith only [hE, hq₀ A, hq₀ C, hq₀ D])
  have hC' := hh C hC (by nlinarith [sq_nonneg ‖V A‖, sq_nonneg ‖V B‖, sq_nonneg ‖V D‖])
    (by linarith only [hE, hq₀ A, hq₀ B, hq₀ D])
  have hD' := hh D hD (by nlinarith [sq_nonneg ‖V A‖, sq_nonneg ‖V B‖, sq_nonneg ‖V C‖])
    (by linarith only [hE, hq₀ A, hq₀ B, hq₀ C])
  have H : ‖inner ℂ (V Y) v‖ = 1 := by rw [hY, inner_self_eq_norm_sq_to_K, hv]; simp
  rw [← H, hy, map_add, map_sub, map_smul, map_sub, inner_add_left, inner_sub_left,
    inner_smul_left, inner_sub_left]
  apply (norm_add_le _ _).trans
  rw [norm_mul, RCLike.norm_conj, Complex.norm_I, one_mul]
  apply (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans
  linarith only [hA', hB', hC', hD']

/-- The positive unit test at L.14 controls the actual least eigenvalue.
The numerical factor four is independent of the box and Hamiltonian. -/
theorem tfim_gap_from_positive_distance (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L)
    {s M : ℝ} (hs : 0 < s) (hs' : 2*s ≤ 1) (hM : 0 ≤ M)
    (h : ∀ Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
      ∃ z : ℂ, ‖gaussianVectorizeEquiv _ Y - z • tfimGaussianGibbsVector L b K g‖ ≤
        M * (gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y)^s) :
    1 ≤ 4 * (M * (tfimGaussianKMSGap L b K g)^s) := by
  refine tfim_gap_from_positive_distance_add L b K g hL (δ := 0) hs hs' hM le_rfl ?_ |>.trans ?_
  · simpa only [zero_add] using h
  · simp

end TFIMCKG
