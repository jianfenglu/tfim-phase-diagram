module

public import TFIMCKG.NewResults.Interpolation.Budget
public import TFIMCKG.NewResults.ShortRoot.Local
public import TFIMCKG.RegionalCoherentShift

/-! Complete the Gaussian square before applying the averaged upper estimate.
The new frequency mark depends only on the old mark and the shift s − 1/2.
See Appendix L, L5779. -/

@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set NormedSpace
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def shortRootShiftedMark (b : ℝ → ℂ) (a z : ℝ) : ℂ :=
  b (z-2*a) * (Real.exp (a*(z-2*a)+a^2) : ℂ)

theorem shortRootShiftedMark_continuous {b : ℝ → ℂ} (hb : Continuous b) (a : ℝ) :
    Continuous (shortRootShiftedMark b a) := by
  unfold shortRootShiftedMark
  fun_prop

theorem shortRootShiftedMark_compact {b : ℝ → ℂ} (hc : HasCompactSupport b) (a : ℝ) :
    HasCompactSupport (shortRootShiftedMark b a) := by
  have h : HasCompactSupport (fun z => b (z-2*a)) := by
    simp only [sub_eq_add_neg]
    exact hc.comp_homeomorph (Homeomorph.addRight (-(2*a)))
  exact h.mul_right (f' := fun z => (Real.exp (a*(z-2*a)+a^2) : ℂ))

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem shortRoot_translate_mark {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) {b : ℝ → ℂ} (hb : Continuous b) (hc : HasCompactSupport b) (a : ℝ) :
    gaussianModularAt Q (∫ z, b z • gaussianJump Q A z) a =
      ∫ z, shortRootShiftedMark b a z • gaussianJump Q A z := by
  let G := (LinearMap.mulLeftRight ℂ (exp ((a:ℂ) • Q), exp (((-a:ℝ):ℂ) • Q))).toContinuousLinearMap
  change G (∫ z, b z • gaussianJump Q A z) = _
  rw [← G.integral_comp_comm (shortRoot_mark_integrable hQ A hb hc),
    ← integral_add_right_eq_self (fun z => shortRootShiftedMark b a z • gaussianJump Q A z) (2*a)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [map_smul]
  change b z • gaussianModularAt Q (gaussianJump Q A z) a = _
  rw [gaussianModularAt_jump_shift hQ, shortRootShiftedMark, add_sub_cancel_right,
    ← Complex.coe_smul, smul_smul]

theorem shortRoot_shift_half (Q A : Matrix n n ℂ) (s : ℝ) :
    exteriorImaginaryHalf ((2*s) • Q) A =
      exteriorImaginaryHalf Q (gaussianModularAt Q A (s-1/2)) := by
  rw [shortRoot_shift_eq]
  symm
  unfold exteriorImaginaryHalf gaussianModularAt
  rw [← mul_assoc, ← mul_assoc, ← exterior_exp_smul_add, mul_assoc, ← exterior_exp_smul_add]
  push_cast
  ring_nf

private def topMap (Q H : Matrix n n ℂ) (s v : ℝ) (z : ℂ) :
    Matrix n n ℂ →ₗ[ℂ] EuclideanSpace ℂ (n × n) where
  toFun T := gaussianVectorizeEquiv n (shortRootFamily Q H
    (heisenbergTime Q (exteriorImaginaryHalf ((2*s) • Q) T) v) z)
  map_add' T T' := by
    simp only [shortRootFamily, heisenbergTime, exteriorImaginaryHalf,
      mul_add, add_mul, add_sub_add_comm, smul_add, map_add]
  map_smul' c T := by
    simp only [shortRootFamily, heisenbergTime, exteriorImaginaryHalf, Matrix.mul_smul,
      Matrix.smul_mul, ← smul_sub, smul_comm (Complex.exp _), map_smul, RingHom.id_apply]

private theorem topMap_time (Q H M : Matrix n n ℂ) (s v : ℝ) (z : ℂ) (x : ℝ) :
    topMap Q H s v z (heisenbergTime Q M x) =
      gaussianVectorizeEquiv n (shortRootFamily Q H (exteriorImaginaryHalf Q
        (heisenbergTime Q (heisenbergTime Q (gaussianModularAt Q M (s-1/2)) v) x)) z) := by
  change gaussianVectorizeEquiv n (shortRootFamily Q H
    (heisenbergTime Q (exteriorImaginaryHalf ((2*s) • Q) (heisenbergTime Q M x)) v) z) = _
  rw [shortRoot_shift_time, shortRoot_shift_half, shortRoot_half_time, shortRoot_half_time,
    shortRoot_heisenberg_add, shortRoot_heisenberg_add, add_comm x v]

/-- This constant is independent of the system, state and proposal.
The normalization factor is the reciprocal of the clock window length. -/
def shortRootMarkConstant (b : ℝ → ℂ) (s h : ℝ) : ℝ :=
  |(2*h)⁻¹| * (shortRootTopConstant *
    Real.sqrt (∫ z, ‖shortRootShiftedMark b (s-1/2) z‖^2 / gaussianWeight z))

theorem shortRootMarkConstant_nonneg (b : ℝ → ℂ) (s h : ℝ) :
    0 ≤ shortRootMarkConstant b s h :=
  mul_nonneg (abs_nonneg _) (mul_nonneg shortRootTopConstant_pos.le (Real.sqrt_nonneg _))

/-- Uniform damped top estimate at every point on the upper line, for the
clock average of a compact frequency mark applied to the original row. -/
theorem shortRoot_mark_upper [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (r : FaithfulDensityMatrix n) {b : ℝ → ℂ} (hb : Continuous b)
    (hc : HasCompactSupport b) {h : ℝ} (hh : h ≤ 1) (s v : ℝ) {z : ℂ} (hz : z.re = 1/2) :
    let M := ∫ w, b w • gaussianJump Q A w
    let T := (2*h)⁻¹ • (∫ x in Icc (-h) h, heisenbergTime Q M x)
    let H := matrixLog r.matrix r.posDef
    ‖gaussianVectorizeEquiv n (shortRootFamily Q H
      (heisenbergTime Q (exteriorImaginaryHalf ((2*s) • Q) T) v) z)‖ ≤
      shortRootMarkConstant b s h * Real.exp (Real.pi*|v|) *
        Real.sqrt (gaussianParentProposalForm Q A (CFC.sqrt r.matrix)) := by
  intro M T H
  let F := (topMap Q H s v z).toContinuousLinearMap.restrictScalars ℝ
  have hM : Continuous (heisenbergTime Q M) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_heisenbergTime_cut Q M x).continuousAt
  have hi : IntegrableOn (heisenbergTime Q M) (Icc (-h) h) :=
    hM.continuousOn.integrableOn_compact isCompact_Icc
  change ‖F ((2*h)⁻¹ • (∫ x in Icc (-h) h, heisenbergTime Q M x))‖ ≤ _
  rw [map_smul, norm_smul, Real.norm_eq_abs, ← F.integral_comp_comm hi]
  unfold shortRootMarkConstant
  rw [mul_assoc |(2*h)⁻¹|, mul_assoc |(2*h)⁻¹|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change ‖∫ x in Icc (-h) h, topMap Q H s v z (heisenbergTime Q M x)‖ ≤ _
  have hline : z = 1/2 - Complex.I * (↑(-z.im) : ℂ) := by
    apply Complex.ext <;> simp [hz]
  rw [hline]
  simp_rw [topMap_time, show gaussianModularAt Q M (s-1/2) = _ from
    shortRoot_translate_mark hQ A hb hc (s-1/2)]
  exact shortRoot_damped_upper hQ A r (shortRootShiftedMark_continuous hb _)
    (shortRootShiftedMark_compact hc _) hh v (-z.im)

theorem shortRoot_mark_upper_unit [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A X : Matrix n n ℂ) (hX : X.PosDef) (hn : ‖gaussianVectorizeEquiv n X‖ = 1)
    {b : ℝ → ℂ} (hb : Continuous b) (hc : HasCompactSupport b) {h : ℝ} (hh : h ≤ 1)
    (s v : ℝ) {z : ℂ} (hz : z.re = 1/2) :
    let M := ∫ w, b w • gaussianJump Q A w
    let T := (2*h)⁻¹ • (∫ x in Icc (-h) h, heisenbergTime Q M x)
    let H := matrixLog (X^2) ((hX.posSemidef.pow 2).posDef_iff_isUnit.mpr (hX.isUnit.pow 2))
    ‖gaussianVectorizeEquiv n (shortRootFamily Q H
      (heisenbergTime Q (exteriorImaginaryHalf ((2*s) • Q) T) v) z)‖ ≤
      (1 + shortRootMarkConstant b s h) * Real.exp (Real.pi*|v|) *
        Real.sqrt (gaussianParentProposalForm Q A X) := by
  have htr : (X^2).trace = 1 := by
    have ht := gaussianVectorize_inner X X
    rw [inner_self_eq_norm_sq_to_K, hn, RCLike.ofReal_one, one_pow,
      gaussianHSPairing, hX.isHermitian.eq, ← sq] at ht
    exact ht.symm
  let r : FaithfulDensityMatrix n :=
    ⟨X^2, (hX.posSemidef.pow 2).posDef_iff_isUnit.mpr (hX.isUnit.pow 2), htr⟩
  have hs : CFC.sqrt r.matrix = X := CFC.sqrt_sq X (Matrix.nonneg_iff_posSemidef.mpr hX.posSemidef)
  have hu := shortRoot_mark_upper hQ A r hb hc hh s v hz
  dsimp only at hu
  rw [hs] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)
    (Real.sqrt_nonneg _))

end TFIMCKG
