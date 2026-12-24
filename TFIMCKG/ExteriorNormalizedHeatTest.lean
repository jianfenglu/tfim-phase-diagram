module
public import TFIMCKG.ExteriorBlockAbsoluteEnergy
public import TFIMCKG.ExteriorHeatTestScalars
public import TFIMCKG.ExteriorLocalEquilibrium

/-! Corollary 4.7(ii) at the level of quadratic forms. Both filters
appear in the quadratic sandwich. No lower bound on the norm of the
filtered vector (or on any density eigenvalue) is imposed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

theorem exterior_unnormalized_positive_test {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian)
    (Z O : Matrix n n ℂ) (hZ : Z.PosSemidef) (w : ℝ) (hw : 0≤w) (hw₁ : w≤1)
    (hZt : Z.trace=(w:ℂ)) (f η C M : ℝ) (hf : 0≤f) (hη : 0≤η)
    (hC : 0≤C) (hM : 0≤M)
    (hE : gaussianParentForm Q p (CFC.sqrt Z)≤M)
    (hlocal : ∀ r : Matrix n n ℂ, r.PosSemidef → (Matrix.trace r = (1:ℂ)) →
      |((r-(gibbsDensity Q hQ).matrix)*O).trace.re| ≤
        f+Real.sqrt (2*(η+C*Real.sqrt (gaussianParentForm Q p (CFC.sqrt r))))) :
    |((Z-(w:ℂ) • (gibbsDensity Q hQ).matrix)*O).trace.re|≤
      f+Real.sqrt (2*η)+Real.sqrt (2*C)*Real.sqrt (Real.sqrt M) := by
  by_cases h : w=0
  · have hz : Z=0 := hZ.trace_eq_zero_iff.mp (by simpa [h] using hZt)
    rw [hz,h]
    simp only [Complex.ofReal_zero,zero_smul,sub_zero,zero_mul,Matrix.trace_zero,Complex.zero_re,abs_zero]
    positivity
  · let r : Matrix n n ℂ := ((w⁻¹:ℝ):ℂ) • Z
    have hi : 0≤((w⁻¹:ℝ):ℂ) := by exact_mod_cast inv_nonneg.mpr hw
    have hr : r.PosSemidef := hZ.smul hi
    have htr : r.trace=1 := by
      simp [r,Matrix.trace_smul,hZt,h]
    let σ := (gibbsDensity Q hQ).matrix
    let v := gaussianParentForm Q p (CFC.sqrt r)
    have hv : 0≤v := gaussianParentForm_nonneg Q p _
    have he : w*v=gaussianParentForm Q p (CFC.sqrt Z) := by
      unfold v r
      rw [exterior_parent_energy_normalized_sqrt hQ p hp hZ w⁻¹ (by positivity),
        ←mul_assoc,mul_inv_cancel₀ h,one_mul]
    have hrew : (w:ℂ) • r=Z := by
      unfold r
      rw [smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ h,Complex.ofReal_one,one_smul]
    have htrace : |((Z-(w:ℂ) • σ)*O).trace.re|=
        w*|((r-σ)*O).trace.re| := by
      rw [←hrew,←smul_sub,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,
        abs_mul,abs_of_nonneg hw]
    rw [htrace]
    change w*|((r-(gibbsDensity Q hQ).matrix)*O).trace.re|≤_
    apply (mul_le_mul_of_nonneg_left (hlocal r hr htr) hw).trans
    rw [mul_add]
    have hh := exterior_normalized_heat_scalar hw hw₁ hη hC hv hM (he.le.trans hE)
    have hh₀ := mul_le_of_le_one_left hf hw₁
    linarith only [hh,hh₀]

set_option maxHeartbeats 1000000 in
theorem exterior_tfim_heat_quadratic_bound
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ)
    (O X : Matrix (SpinConfig B × SpinConfig (SpinOutside B)) (SpinConfig B × SpinConfig (SpinOutside B)) ℂ)
    (hO : ‖O‖≤1) (hX : cutHSNorm X^2≤1)
    (f η t : ℝ) (hf : 0≤f) (hη : 0<η) (hη₁ : η≤1) (ht : 0<t) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L bnd K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian
      (exteriorRegisterReindex e).toStarAlgHom (hamiltonian_isHermitian L bnd K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    let Y := NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) X
    let w := cutHSNorm Y^2
    let σ := (gibbsDensity Q hQ).matrix
    let C := Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)
    let D := f+Real.sqrt (2*η)+Real.sqrt (2*C)*Real.sqrt (Real.sqrt (1/(Real.exp 1*t)))
    exteriorTiltTestEnvelope Q hQ O f →
    |((Y*Yᴴ-(w:ℂ) • σ)*O).trace.re|≤D ∧
    |((Yᴴ*Y-(w:ℂ) • σ)*O).trace.re|≤D := by
  intro e Q hQ p Y w σ C D hTilt
  have hp (j : B×Fin 3) : (p j).IsHermitian :=
    physicalEmbedding_hermitian (exteriorRegisterReindex e).toStarAlgHom (pauliProposals_isHermitian L _)
  have hn (j : B×Fin 3) : ‖p j‖≤1 := by
    change ‖exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)‖≤1
    rw [exteriorRegisterReindex_norm]
    exact norm_pauliProposals_spectral_le ..
  have hw : 0≤w := sq_nonneg _
  have hw₁ : w≤1 := (exterior_parent_heat_hs_contraction hQ p hp hn t ht.le X).trans hX
  have hcap : gaussianParentForm Q p Y≤1/(2*Real.exp 1*t) :=
    (exterior_parent_energy_cap hQ p hp hn t ht X).trans (div_le_div_of_nonneg_right hX (by positivity))
  have ht2 : (Yᴴ*Y).trace=(w:ℂ) := by
    rw [trace_conjTranspose_mul_eq_gaussianHSNormSq]
    change (gaussianHSNormSq Y:ℂ)=((cutHSNorm Y^2:ℝ):ℂ)
    rw [cutHSNorm_sq]
  have ht1 : (Y*Yᴴ).trace=(w:ℂ) := (Matrix.trace_mul_comm Y Yᴴ).trans ht2
  have hab := exterior_gaussian_both_absolute_energies hQ p hp Y
  have hm : 0≤1/(Real.exp 1*t) := by positivity
  have hB : 2*(1/(2*Real.exp 1*t))=1/(Real.exp 1*t) := by ring
  have hh1 : gaussianParentForm Q p (CFC.sqrt (Y*Yᴴ))≤1/(Real.exp 1*t) := by
    have H := gaussianParentForm_nonneg Q p (CFC.sqrt (Yᴴ*Y))
    linarith only [hcap,hab,H,hB]
  have hh2 : gaussianParentForm Q p (CFC.sqrt (Yᴴ*Y))≤1/(Real.exp 1*t) := by
    have H := gaussianParentForm_nonneg Q p (CFC.sqrt (Y*Yᴴ))
    linarith only [hcap,hab,H,hB]
  have htest (Z : Matrix (SpinConfig B × SpinConfig (SpinOutside B))
      (SpinConfig B × SpinConfig (SpinOutside B)) ℂ)
      (hz : Z.PosSemidef) (hztr : Z.trace=(w:ℂ))
      (henergy : gaussianParentForm Q p (CFC.sqrt Z)≤1/(Real.exp 1*t)) :
      |((Z-(w:ℂ) • σ)*O).trace.re|≤D := by
    apply exterior_unnormalized_positive_test hQ p hp Z O hz w hw hw₁ hztr f η C _ hf hη.le
      (Real.exp_nonneg _) hm henergy
    intro r hr htr
    exact exterior_tfim_local_test_all_states L B bnd K g r O hr htr hO f hη hη₁ hTilt
  exact ⟨htest _ (Matrix.posSemidef_self_mul_conjTranspose Y) ht1 hh1,
    htest _ (Matrix.posSemidef_conjTranspose_mul_self Y) ht2 hh2⟩

end TFIMCKG
