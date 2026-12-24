module
public import TFIMCKG.CriticalTFIMDarkCutShellFamily
public import TFIMCKG.CriticalDissipativeMatrixSquareEnvelope
public import TFIMCKG.CriticalGaussianJumpCutIntegratedWeight
import all TFIMCKG.GaussianLocalParent

/-! The true weighted Gaussian/Bohr clock makes every member of the
actual nested jump family admissible for the contractivity and locality
constructions. The continuous-time envelope is square-integrable;
no frequency truncation is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical CStarAlgebra Matrix Matrix.Norms.L2Operator

theorem criticalTFIMDarkCutMatrixFamily_continuous (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (r : ℕ) : Continuous (criticalTFIMDarkCutMatrixFamily L b K g x r) := by
  by_cases hr : r=0
  · simp only [hr]
    exact continuous_const
  · apply continuous_prod_of_discrete_left.mpr
    intro a
    let H := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
    let S := pauliProposals L (x,a)
    let e := (criticalDissipativePairedCLE (Site L)).symm
    have he : Continuous e := e.continuous
    have hh : Continuous (fun p : ℝ×ℝ=>criticalGaussianParentJumpCLM H S p.1 p.2) :=
      criticalGaussianParentJumpCLM_jointContinuous
        (isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g) S
    have hid (p : ℝ×ℝ) : criticalTFIMDarkCutMatrixFamily L b K g x r (a,p)=
        e (criticalGaussianParentJumpCLM H S p.1 p.2) := by
      change _=(exteriorLRPairedMap (Site L)).symm (criticalGaussianParentJumpCLM H S p.1 p.2)
      rw [←criticalGaussianPairedJumpMatrix_eq_CKG,StarAlgEquiv.symm_apply_apply]
      simp only [criticalTFIMDarkCutMatrixFamily,hr,ite_false,H,S]
    rw [funext hid]
    exact he.comp hh

theorem criticalTFIMDarkCutMatrixFamily_square_integrable
    (L : ℕ) (b : Boundary) (K g : ℝ) (x : Site L) (r : ℕ) :
    Integrable (fun p=>‖criticalTFIMDarkCutMatrixFamily L b K g x r p‖^2)
      criticalGaussianPauliClockMeasure := by
  let J := criticalTFIMDarkCutMatrixFamily L b K g x r
  have hj : Continuous J := criticalTFIMDarkCutMatrixFamily_continuous L b K g x r
  apply criticalGaussianPauliClock_integrable_of_slices
  · exact (hj.norm.pow 2).aestronglyMeasurable
  · intro a
    rw [criticalGaussianClock_integrable_iff]
    obtain ⟨B,_,_,hB,_,_,hCut⟩ := tfimCriticalDarkJump_cut_pointwise K g
    let F (z : ℝ) := B^2*(gaussianWeight z*(1+Real.exp (z/2+1/4))^2)
    have hF : Integrable F := integrable_gaussianCutFrequency.const_mul _
    have hmaj := integrable_gaussianParentTimeWeight.mul_prod hF
    rw [←Measure.volume_eq_prod] at hmaj
    have hw : Continuous gaussianWeight := by unfold gaussianWeight; fun_prop
    have hj' : Continuous fun p : ℝ×ℝ=>J (a,p) :=
      hj.comp (continuous_const.prodMk continuous_id)
    refine hmaj.mono' (((continuous_gaussianParentTimeWeight.comp continuous_fst).mul
      (hw.comp continuous_snd)).smul (hj'.norm.pow 2)).aestronglyMeasurable
      (ae_of_all _ ?_)
    intro p
    have hN : ‖J (a,p)‖≤B*(1+Real.exp (p.2/2+1/4)) := by
      by_cases hr : r=0
      · subst r
        simp only [J,criticalTFIMDarkCutMatrixFamily_zero,norm_zero]
        positivity
      · have he := (hCut L b x r (Nat.pos_of_ne_zero hr) a p.1 p.2).2.1
        have ht := criticalTFIMDarkCutMatrixFamily_action L b K g x r
          (Nat.pos_of_ne_zero hr) (a,p)
        rw [←ht,exterior_lr_pairedMap_norm] at he
        exact he
    have hsq : ‖J (a,p)‖^2≤(B*(1+Real.exp (p.2/2+1/4)))^2 := by gcongr
    simp only [smul_eq_mul,Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg
      (mul_nonneg (gaussianParentTimeWeight_pos _).le (gaussianWeight_pos _).le)
      (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (gaussianParentTimeWeight_pos _).le (gaussianWeight_pos _).le)).trans_eq
      (by dsimp [F]; ring)

theorem criticalTFIMDarkCutMatrixFamily_integrable
    (L : ℕ) (b : Boundary) (K g : ℝ) (x : Site L) (r : ℕ) :
    let J := criticalTFIMDarkCutMatrixFamily L b K g x r
    Integrable (fun p=>criticalDissipativeMatrixJump (J p)) criticalGaussianPauliClockMeasure ∧
    Integrable (fun p=>criticalDissipativeMatrixConj (J p)) criticalGaussianPauliClockMeasure ∧
    Integrable (fun p=>(J p)ᴴ*J p) criticalGaussianPauliClockMeasure :=
  criticalDissipativeMatrix_integrable_of_square criticalGaussianPauliClockMeasure _
    (criticalTFIMDarkCutMatrixFamily_continuous L b K g x r).aestronglyMeasurable
    (criticalTFIMDarkCutMatrixFamily_square_integrable L b K g x r)

end TFIMCKG
