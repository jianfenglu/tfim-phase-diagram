module
public import TFIMCKG.ExteriorHeatEnergyCap
public import TFIMCKG.ExteriorHeatCross

/-! Positive, scalar trace normalization and the exact square-root
budget used to reach the filtered-observable estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

theorem exterior_generator_energy_smul (G : Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
    (Y : Matrix n n ℂ) (c : ℝ) :
    exteriorGeneratorEnergy G ((c:ℂ) • Y)=c^2*exteriorGeneratorEnergy G Y := by
  unfold exteriorGeneratorEnergy
  simp only [Matrix.conjTranspose_smul,map_smul,←smul_neg,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,Complex.star_def,Complex.conj_ofReal,←mul_assoc,
    ←Complex.ofReal_mul,Complex.re_ofReal_mul,pow_two]

theorem exterior_parent_energy_smul {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (Y : Matrix n n ℂ) (c : ℝ) :
    gaussianParentForm Q p ((c:ℂ) • Y)=c^2*gaussianParentForm Q p Y := by
  simp only [gaussianParentForm_eq_neg_doubledGenerator hQ p hp]
  change exteriorGeneratorEnergy (exteriorDoubledHeatGenerator hQ p) ((c:ℂ) • Y)=
    c^2*exteriorGeneratorEnergy (exteriorDoubledHeatGenerator hQ p) Y
  exact exterior_generator_energy_smul (exteriorDoubledHeatGenerator hQ p) Y c

theorem exterior_sqrt_nonneg_smul {A : Matrix n n ℂ} (hA : A.PosSemidef) (c : ℝ) (hc : 0≤c) :
    CFC.sqrt ((c:ℂ) • A)=((Real.sqrt c:ℝ):ℂ) • CFC.sqrt A := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←Complex.ofReal_mul,
      Real.mul_self_sqrt hc,CFC.sqrt_mul_sqrt_self _ hA.nonneg]
  · change 0≤(Real.sqrt c) • CFC.sqrt A
    have hp : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    exact (hp.smul (Real.sqrt_nonneg c)).nonneg

theorem exterior_parent_energy_normalized_sqrt {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (c : ℝ) (hc : 0≤c) :
    gaussianParentForm Q p (CFC.sqrt ((c:ℂ) • A))=c*gaussianParentForm Q p (CFC.sqrt A) := by
  rw [exterior_sqrt_nonneg_smul hA c hc,exterior_parent_energy_smul hQ p hp,
    Real.sq_sqrt hc]

theorem exterior_sqrt_sum_le {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
    Real.sqrt (u+v)≤Real.sqrt u+Real.sqrt v := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have H := mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
    nlinarith only [H,Real.sq_sqrt hu,Real.sq_sqrt hv]

theorem exterior_normalized_heat_scalar
    {p η C v M : ℝ} (hp : 0≤p) (hp₁ : p≤1) (hη : 0≤η) (hC : 0≤C)
    (hv : 0≤v) (hM : 0≤M) (hE : p*v≤M) :
    p * Real.sqrt (2*(η+C*Real.sqrt v)) ≤
      Real.sqrt (2*η)+Real.sqrt (2*C)*Real.sqrt (Real.sqrt M) := by
  have he := (Real.sqrt_mul (sq_nonneg p) v).symm
  rw [Real.sqrt_sq hp] at he
  have hvM : p*Real.sqrt v≤Real.sqrt M := by
    rw [he]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hp₁)]) hv).trans hE)
  have hpv : p*p*Real.sqrt v≤Real.sqrt M := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hp₁).trans hvM
  have hsplit := exterior_sqrt_sum_le (u:=2*η) (v:=2*C*Real.sqrt v) (by positivity) (by positivity)
  rw [show 2*(η+C*Real.sqrt v)=2*η+2*C*Real.sqrt v by ring]
  apply (mul_le_mul_of_nonneg_left hsplit hp).trans
  rw [mul_add,Real.sqrt_mul (show 0≤2*C by positivity)]
  apply add_le_add (mul_le_of_le_one_left (by positivity) hp₁)
  have hmul := Real.sqrt_mul (sq_nonneg p) (Real.sqrt v)
  rw [Real.sqrt_sq hp] at hmul
  have hsv : p*Real.sqrt (Real.sqrt v) ≤ Real.sqrt (Real.sqrt M) := by
    rw [←hmul]
    apply Real.sqrt_le_sqrt
    simpa only [pow_two] using hpv
  calc
    _ = Real.sqrt (2*C)*(p*Real.sqrt (Real.sqrt v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsv (Real.sqrt_nonneg _)

end TFIMCKG
