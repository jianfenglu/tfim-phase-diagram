module
public import TFIMCKG.ExteriorClockTraceTest
public import TFIMCKG.ExteriorNormalizedHeatTest

/-! Expectation stationarity after physical regional heat: the two
literal marginals Y Y† and Y† Y have the same clock error, even when singular. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

theorem exterior_unnormalized_clock_trace {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian)
    (Z X : Matrix n n ℂ) (hZ : Z.PosSemidef) (w : ℝ) (hw : 0≤w) (hw₁ : w≤1)
    (hZt : Z.trace=(w:ℂ)) (ζ A M : ℝ) (hζ : 0≤ζ) (hA : 0≤A)
    (hE : gaussianParentForm Q p (CFC.sqrt Z)≤M)
    (hlocal : ∀ r : Matrix n n ℂ, r.PosSemidef → (Matrix.trace r=(1:ℂ)) →
      |(X*r).trace.re|≤ ζ+A*Real.sqrt (gaussianParentForm Q p (CFC.sqrt r))) :
    |(X*Z).trace.re| ≤ ζ+A*Real.sqrt M := by
  by_cases h : w=0
  · have hz : Z=0 := hZ.trace_eq_zero_iff.mp (by simpa [h] using hZt)
    rw [hz]
    simp only [Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re,abs_zero]
    positivity
  · let r : Matrix n n ℂ := ((w⁻¹:ℝ):ℂ) • Z
    have hi : 0≤((w⁻¹:ℝ):ℂ) := by exact_mod_cast inv_nonneg.mpr hw
    have hr : r.PosSemidef := hZ.smul hi
    have htr : r.trace=1 := by simp [r,Matrix.trace_smul,hZt,h]
    let v := gaussianParentForm Q p (CFC.sqrt r)
    have hv : 0≤v := gaussianParentForm_nonneg Q p _
    have he : w*v=gaussianParentForm Q p (CFC.sqrt Z) := by
      unfold v r
      rw [exterior_parent_energy_normalized_sqrt hQ p hp hZ w⁻¹ (by positivity),
        ←mul_assoc,mul_inv_cancel₀ h,one_mul]
    have he' : w^2*v≤M := by
      have hh : w^2≤w := by nlinarith only [mul_nonneg hw (sub_nonneg.mpr hw₁)]
      exact (mul_le_mul_of_nonneg_right hh hv).trans (he.le.trans hE)
    have hb := Real.sqrt_le_sqrt he'
    rw [Real.sqrt_mul (sq_nonneg w),Real.sqrt_sq hw] at hb
    have hrew : (w:ℂ) • r=Z := by
      unfold r
      rw [smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ h,Complex.ofReal_one,one_smul]
    rw [←hrew,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,abs_mul,abs_of_nonneg hw]
    apply (mul_le_mul_of_nonneg_left (hlocal r hr htr) hw).trans
    rw [mul_add,mul_left_comm w A (Real.sqrt v)]
    exact add_le_add (mul_le_of_le_one_left hζ hw₁) (mul_le_mul_of_nonneg_left hb hA)

theorem exterior_tfim_heat_clock_trace (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g : ℝ)
    (s t : ℝ) (ht : 0<t) (X Z : SpinCutMatrix (Site L)) (hZ : cutHSNorm Z^2≤1)
    (hX : X∈spinCutAlgebra (B:Set _)) (hXn : ‖X‖≤1)
    (ζ : ℝ) (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    let Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    let p := exteriorTFIMRegionalProposal L B
    let Y := NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) Z
    let V := heisenbergTime Q X s-X
    let A := Real.exp (exteriorClockLocalExponent K g*(exteriorClockSize B.card ζ)^2+2*Real.pi*|s|)
    |(V*(Y*Yᴴ)).trace.re| ≤ ζ+A*Real.sqrt (1/(Real.exp 1*t)) ∧
    |(V*(Yᴴ*Y)).trace.re| ≤ ζ+A*Real.sqrt (1/(Real.exp 1*t)) := by
  intro Q hQ p Y V A
  let w := cutHSNorm Y^2
  have hp (i : B×Fin 3) : (p i).IsHermitian := pauliProposals_isHermitian L _
  have hn (i : B×Fin 3) : ‖p i‖≤1 := norm_pauliProposals_spectral_le ..
  have hw : 0≤w := sq_nonneg _
  have hw₁ : w≤1 := (exterior_parent_heat_hs_contraction hQ p hp hn t ht.le Z).trans hZ
  have hcap : gaussianParentForm Q p Y≤1/(2*Real.exp 1*t) :=
    (exterior_parent_energy_cap hQ p hp hn t ht Z).trans (div_le_div_of_nonneg_right hZ (by positivity))
  have ht2 : (Yᴴ*Y).trace=(w:ℂ) := by
    rw [trace_conjTranspose_mul_eq_gaussianHSNormSq]
    change (gaussianHSNormSq Y:ℂ)=((cutHSNorm Y^2:ℝ):ℂ)
    rw [cutHSNorm_sq]
  have ht1 : (Y*Yᴴ).trace=(w:ℂ) := (Matrix.trace_mul_comm Y Yᴴ).trans ht2
  have hab := exterior_gaussian_both_absolute_energies hQ p hp Y
  have hB : 2*(1/(2*Real.exp 1*t))=1/(Real.exp 1*t) := by ring
  have htest (R : SpinCutMatrix (Site L)) (hR : R.PosSemidef) (hRt : R.trace=(w:ℂ))
      (hEr : gaussianParentForm Q p (CFC.sqrt R)≤1/(Real.exp 1*t)) :
      |(V*R).trace.re| ≤ ζ+A*Real.sqrt (1/(Real.exp 1*t)) := by
    apply exterior_unnormalized_clock_trace hQ p hp R V hR w hw hw₁ hRt ζ A _ hζ.le (Real.exp_nonneg _) hEr
    intro q hq hqt
    exact exterior_tfim_modular_clock_trace_all_states L B b K g s q X hq hqt hX hXn hζ hζ₁
  exact ⟨htest _ (Matrix.posSemidef_self_mul_conjTranspose Y) ht1
      (by linarith only [hcap,hab,hB,gaussianParentForm_nonneg Q p (CFC.sqrt (Yᴴ*Y))]),
    htest _ (Matrix.posSemidef_conjTranspose_mul_self Y) ht2
      (by linarith only [hcap,hab,hB,gaussianParentForm_nonneg Q p (CFC.sqrt (Y*Yᴴ))])⟩

end TFIMCKG
