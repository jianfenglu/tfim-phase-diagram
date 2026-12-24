module
public import TFIMCKG.ExteriorWeylFactors

/-! Module-safe lift from proposal words to every supported contraction.
All factors have literal support on the chosen physical region. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker

variable {n : Type*} [Fintype n] [DecidableEq n]

def exteriorMismatchLinear (Q : Matrix n n ℂ) (r : FaithfulDensityMatrix n) (t : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := (heisenbergTime Q X t-heisenbergTime (matrixLog r.matrix r.posDef) X (-t))*CFC.sqrt r.matrix
  map_add' X Y := by unfold heisenbergTime;noncomm_ring
  map_smul' c X := by
    simp only [heisenbergTime,Matrix.smul_mul,Matrix.mul_smul,←smul_sub,RingHom.id_apply]

theorem exterior_cutHSNorm_smul (c : ℂ) (Y : Matrix n n ℂ) : cutHSNorm (c • Y)=‖c‖*cutHSNorm Y := by
  open scoped Matrix.Norms.Frobenius in exact norm_smul c Y

theorem exterior_embedded_weyl_coeff_le {s : Type*} [Fintype s] [DecidableEq s]
    (B : Finset s) (A : SpinCutMatrix B) (a b : SpinConfig B) :
    ‖exteriorWeylCoefficient A a b‖≤‖spinEmbedInterior B A‖ := by
  let e := spinRegisterSplit B
  let o : SpinConfig (SpinOutside B) := fun _=>false
  let C := ‖spinEmbedInterior B A‖
  have hc : 0<(Fintype.card (SpinConfig B):ℝ) := by exact_mod_cast Fintype.card_pos
  have hentry (i j : SpinConfig B) : ‖A i j‖≤C := by
    have h := exterior_spectral_entry_le (spinEmbedInterior B A) (e.symm (i,o)) (e.symm (j,o))
    rw [spinEmbedInterior_entries] at h
    change ‖(A ⊗ₖ (1 : SpinCutMatrix (SpinOutside B))) (e (e.symm (i,o))) (e (e.symm (j,o)))‖≤C at h
    simpa only [Equiv.apply_symm_apply,Matrix.kronecker_apply,Matrix.one_apply_eq,mul_one] using h
  unfold exteriorWeylCoefficient
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have h : ‖∑ v : SpinConfig B, exteriorWalsh b v * A (exteriorSpinXor a v) v‖≤
      (Fintype.card (SpinConfig B):ℝ)*C := by
    apply (norm_sum_le _ _).trans
    rw [show (Fintype.card (SpinConfig B):ℝ)*C = ∑ _v : SpinConfig B,C by
      simp [Finset.sum_const,nsmul_eq_mul]]
    exact Finset.sum_le_sum fun v _=>by rw [norm_mul,exterior_walsh_norm,one_mul];exact hentry _ _
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)).trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul])

def exteriorClockWordError (N : ℕ) (K g W w : ℝ) : ℝ :=
  let ε := exteriorClockTruncError K g W
  (N:ℝ)*ε*(1+ε)^N+10*max |K| |g| *(N:ℝ)*w

def exteriorClockWordEnergyPrice (N : ℕ) (W : ℝ) : ℝ :=
  (exteriorClockEndpointCap W)^(2*N)*(N:ℝ)*(|(2*Real.pi*gaussianNormalization)⁻¹| *
    (Real.sqrt (2*W)*Real.exp ((W+1)^2/4)))^2

theorem exterior_clockWordError_nonneg (N : ℕ) (K g W : ℝ) {w : ℝ} (hw : 0≤w) :
    0≤exteriorClockWordError N K g W w := by
  have := exterior_clockTruncError_nonneg K g W
  unfold exteriorClockWordError
  positivity

theorem exterior_clockWordError_mono {m N : ℕ} (hmN : m≤N) (K g W : ℝ) {w : ℝ} (hw : 0≤w) :
    exteriorClockWordError m K g W w≤exteriorClockWordError N K g W w := by
  have he := exterior_clockTruncError_nonneg K g W
  have hm : (m:ℝ)≤(N:ℝ) := by exact_mod_cast hmN
  have hp := pow_le_pow_right₀ (show 1≤1+exteriorClockTruncError K g W by linarith) hmN
  unfold exteriorClockWordError
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hm he) hp (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hw)

theorem exterior_clockWordEnergyPrice_nonneg (N : ℕ) (W : ℝ) :
    0≤exteriorClockWordEnergyPrice N W := by
  have hc : 0≤exteriorClockEndpointCap W := zero_le_one.trans (le_max_left _ _)
  unfold exteriorClockWordEnergyPrice
  positivity

theorem exterior_clockWordEnergyPrice_mono {m N : ℕ} (hmN : m≤N) (W : ℝ) :
    exteriorClockWordEnergyPrice m W≤exteriorClockWordEnergyPrice N W := by
  have hc : 1≤exteriorClockEndpointCap W := le_max_left _ _
  have hc' : 0≤exteriorClockEndpointCap W := zero_le_one.trans hc
  have hm : (m:ℝ)≤(N:ℝ) := by exact_mod_cast hmN
  unfold exteriorClockWordEnergyPrice
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ hc (Nat.mul_le_mul_left _ hmN)) hm (by positivity) (by positivity))
    (sq_nonneg _)

theorem exterior_tfim_all_local_clock (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g t : ℝ)
    (r : FaithfulDensityMatrix (SpinConfig (Site L))) (X : SpinCutMatrix (Site L))
    (hX : X∈spinCutAlgebra (B:Set _)) (hXn : ‖X‖≤1) {W w : ℝ}
    (hW : 0≤W) (hw : 0<w) (hw₁ : w≤1) :
    let Q := hamiltonian L b K g
    let p := exteriorTFIMRegionalProposal L B
    cutHSNorm (exteriorMismatchLinear Q r t X) ≤ (4:ℝ)^B.card*
      (2*exteriorClockWordError B.card K g W w+
        Real.sqrt ((exteriorClockStripConstant t)^2 * exteriorClockWordEnergyPrice B.card W *
          gaussianParentForm Q p (CFC.sqrt r.matrix)/(2*w))) := by
  classical
  intro Q p
  let D := exteriorMismatchLinear Q r t
  let E := gaussianParentForm Q p (CFC.sqrt r.matrix)
  let C := 2*exteriorClockWordError B.card K g W w+
    Real.sqrt ((exteriorClockStripConstant t)^2*exteriorClockWordEnergyPrice B.card W*E/(2*w))
  have hE : 0≤E := gaussianParentForm_nonneg ..
  have hC : 0≤C := add_nonneg (mul_nonneg (by norm_num) (exterior_clockWordError_nonneg _ _ _ _ hw.le))
    (Real.sqrt_nonneg _)
  rw [←spinEmbedInterior_range] at hX
  obtain ⟨A,rfl⟩ := hX
  let T (a d : SpinConfig B) := spinEmbedInterior B (exteriorWeyl a d)
  let k (a d : SpinConfig B) := exteriorWeylCoefficient A a d
  have hex : spinEmbedInterior B A=∑a : SpinConfig B,∑d : SpinConfig B, k a d • T a d := by
    have h := congrArg (spinEmbedInterior B) (exterior_weyl_expansion A)
    simpa only [map_sum,map_smul,k,T] using h
  have hword (a d : SpinConfig B) : cutHSNorm (D (T a d))≤C := by
    have hT := exterior_spinEmbedInterior_weyl B a d
    obtain ⟨z,hz,m,hm,q,hq⟩ := exterior_subWeyl_proposal_word L B
      (exteriorMaskExtension B a) (exteriorMaskExtension B d)
    change cutHSNorm (D (spinEmbedInterior B (exteriorWeyl a d)))≤C
    rw [hT,hq,map_smul,exterior_cutHSNorm_smul,hz,one_mul]
    have h := exterior_tfim_word_clock L B b K g t q r hW hw hw₁
    apply h.trans
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold exteriorClockWordError
      have he := exterior_clockTruncError_nonneg K g W
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) he)
        (pow_le_pow_right₀ (by linarith only [he]) hm) (by positivity) (by positivity)) le_rfl
    · apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exterior_clockWordEnergyPrice_mono hm W)
          (sq_nonneg _)) hE) (by positivity)
  change cutHSNorm (D (spinEmbedInterior B A))≤(4:ℝ)^B.card*C
  rw [hex,map_sum]
  apply (cutHS_finite_sum _).trans
  calc
    _ ≤ ∑a : SpinConfig B,∑d : SpinConfig B,C := by
      apply Finset.sum_le_sum
      intro a _
      rw [map_sum]
      apply (cutHS_finite_sum _).trans
      apply Finset.sum_le_sum
      intro d _
      rw [map_smul,exterior_cutHSNorm_smul]
      exact mul_le_mul ((exterior_embedded_weyl_coeff_le B A a d).trans hXn) (hword a d)
        (cutHSNorm_nonneg _) (by norm_num : (0:ℝ)≤1) |>.trans_eq (one_mul _)
    _ = _ := by
      simp [SpinConfig,Fintype.card_fun,Fintype.card_coe,nsmul_eq_mul]
      rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
      ring

end TFIMCKG
