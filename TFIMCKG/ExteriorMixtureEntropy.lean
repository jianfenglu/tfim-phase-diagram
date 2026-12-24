module
public import TFIMCKG.ExteriorRegularization
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

/-! Entropy regularization costs are local in the interior register.
These estimates derived from operator log monotonicity avoid any
dimension-dependent Fannes estimate on the full joint state. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {n i o : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype i] [DecidableEq i] [Nonempty i] [Fintype o] [DecidableEq o] [Nonempty o]

omit [Nonempty n] in
theorem matrix_weighted_trace_mono {W A B : Matrix n n ℂ} (hW : W.PosSemidef) (h : A≤B) :
    (W*A).trace.re≤(W*B).trace.re := by
  let Y := CFC.sqrt W
  have hs : Y*Y=W := CFC.sqrt_mul_sqrt_self _ hW.nonneg
  have hy : Yᴴ=Y := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hpos := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).conjTranspose_mul_mul_same Y
  have hp := (Complex.nonneg_iff.mp hpos.trace_nonneg).1
  rw [hy,Matrix.trace_mul_cycle,hs,mul_sub,Matrix.trace_sub,Complex.sub_re] at hp
  linarith

omit [Nonempty n] in
theorem faithful_trace_mono (ρ : FaithfulDensityMatrix n) {A B : Matrix n n ℂ} (h : A≤B) :
    (ρ.matrix*A).trace.re≤(ρ.matrix*B).trace.re := matrix_weighted_trace_mono ρ.posDef.posSemidef h

omit [Nonempty n] in
theorem umegakiEntropy_le_log_of_domination (ρ σ : FaithfulDensityMatrix n) {c : ℝ} (hc : 0<c)
    (h : ρ.matrix≤c • σ.matrix) : umegakiEntropy ρ σ≤Real.log c := by
  have hh := CFC.log_le_log h ρ.posDef.isStrictlyPositive
  rw [CFC.log_smul' σ.matrix hc σ.posDef.isStrictlyPositive,Algebra.algebraMap_eq_smul_one] at hh
  have he := faithful_trace_mono ρ hh
  rw [mul_add,Matrix.trace_add,Complex.add_re,Matrix.mul_smul,mul_one,Matrix.trace_smul,ρ.trace_one,Complex.real_smul,mul_one,Complex.ofReal_re] at he
  change (ρ.matrix*(CFC.log ρ.matrix-CFC.log σ.matrix)).trace.re≤_
  rw [mul_sub,Matrix.trace_sub,Complex.sub_re];linarith only [he]

def exteriorObservableEmbedding : Matrix o o ℂ→⋆ₐ[ℂ] Matrix (i×o) (i×o) ℂ :=
  { spinRightTensorAlgHom with
    map_star' := fun X=>by
      change (1:Matrix i i ℂ)⊗ₖXᴴ=((1:Matrix i i ℂ)⊗ₖX)ᴴ
      rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] }

omit [Nonempty o] in
theorem exteriorReference_log_pair (ρ τ : FaithfulDensityMatrix (i×o))
    (hm : exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix) :
    let s := exteriorReference ρ
    (τ.matrix*matrixLog s.matrix s.posDef).trace=(s.matrix*matrixLog s.matrix s.posDef).trace := by
  intro s
  let d := (Fintype.card i:ℝ)
  let Z := d⁻¹ • exteriorPartialTrace ρ.matrix
  let Φ := exteriorObservableEmbedding (i:=i) (o:=o)
  have hZ : Z.PosDef := (exteriorPartialTrace_posDef ρ.posDef).smul (by dsimp [d];positivity)
  have hsc : Φ Z=s.matrix := by
    change (1:Matrix i i ℂ)⊗ₖ (d⁻¹ • exteriorPartialTrace ρ.matrix)=_
    rw [Matrix.kronecker_smul];rfl
  have hc : ContinuousOn Real.log (spectrum ℝ Z) := Real.continuousOn_log.mono (fun x hx=>(hZ.isStrictlyPositive.spectrum_pos hx).ne')
  have hlog : Φ (matrixLog Z hZ)=matrixLog s.matrix s.posDef := by
    change Φ (cfc Real.log Z)=cfc Real.log s.matrix
    calc Φ (cfc Real.log Z)=cfc Real.log (Φ Z) := StarAlgHomClass.map_cfc Φ Real.log Z hc Φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional hZ.isHermitian (physicalEmbedding_hermitian Φ hZ.isHermitian)
         _=cfc Real.log s.matrix := congrArg (fun X:Matrix (i×o) (i×o) ℂ=>cfc Real.log X) hsc
  rw [←hlog]
  change (τ.matrix*((1:Matrix i i ℂ)⊗ₖ matrixLog Z hZ)).trace=
    (s.matrix*((1:Matrix i i ℂ)⊗ₖ matrixLog Z hZ)).trace
  rw [exteriorPartialTrace_trace_pair,exteriorPartialTrace_trace_pair,hm,show exteriorPartialTrace s.matrix=exteriorPartialTrace ρ.matrix from exteriorPartialTrace_reference ρ]

theorem exteriorReference_entropy_difference (ρ : FaithfulDensityMatrix (i×o)) {Q : Matrix (i×o) (i×o) ℂ} (hQ : Q.IsHermitian) :
    let s := exteriorReference ρ
    let σ := gibbsDensity Q hQ
    umegakiEntropy ρ σ-umegakiEntropy s σ=umegakiEntropy ρ s+((ρ.matrix-s.matrix)*Q).trace.re := by
  intro s σ
  have h := congrArg Complex.re (exteriorReference_log_pair ρ ρ rfl)
  change (ρ.matrix*matrixLog s.matrix s.posDef).trace.re=(s.matrix*matrixLog s.matrix s.posDef).trace.re at h
  rw [umegakiEntropy_gibbsDensity,umegakiEntropy_gibbsDensity,umegakiEntropy,mul_sub,sub_mul,Matrix.trace_sub,Matrix.trace_sub,Complex.sub_re,Complex.sub_re,h]
  ring

omit [Nonempty n] in
theorem faithfulMixture_entropy_identity (ρ s r σ : FaithfulDensityMatrix n) (δ : ℝ)
    (hm : r.matrix=(1-δ) • ρ.matrix+δ • s.matrix) :
    umegakiEntropy ρ σ-umegakiEntropy r σ=δ*(umegakiEntropy ρ σ-umegakiEntropy s σ)+
      (1-δ)*umegakiEntropy ρ r+δ*umegakiEntropy s r := by
  let test (A X:Matrix n n ℂ) := (A*X).trace.re
  have hx (X) : test r.matrix X=(1-δ)*test ρ.matrix X+δ*test s.matrix X := by
    dsimp only [test];rw [hm,add_mul,Matrix.trace_add,Complex.add_re,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.trace_smul,Matrix.trace_smul,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  let f (η : FaithfulDensityMatrix n) := matrixLog η.matrix η.posDef
  have he (α β : FaithfulDensityMatrix n) : umegakiEntropy α β=test α.matrix (f α)-test α.matrix (f β) := by
    simp only [umegakiEntropy,mul_sub,Matrix.trace_sub,Complex.sub_re];rfl
  simp only [he,hx];ring

theorem exteriorMixture_entropy_error (ρ : FaithfulDensityMatrix (i×o)) {Q : Matrix (i×o) (i×o) ℂ} (hQ : Q.IsHermitian)
    {δ : ℝ} (hd : 0<δ) (hd₁ : δ<1) :
    let s := exteriorReference ρ
    let r := exteriorMixture ρ δ hd hd₁.le
    let σ := gibbsDensity Q hQ
    umegakiEntropy ρ σ-umegakiEntropy r σ≤
      -(1-δ)*Real.log (1-δ)-δ*Real.log δ+2*δ*Real.log (Fintype.card i:ℝ)+δ*((ρ.matrix-s.matrix)*Q).trace.re := by
  intro s r σ
  have hm := faithfulMixture_entropy_identity ρ s r σ δ rfl
  have h1 : (1-δ) • ρ.matrix≤r.matrix := le_add_of_nonneg_right (smul_nonneg hd.le s.posDef.posSemidef.nonneg)
  have h2 : δ • s.matrix≤r.matrix := (exteriorMixture_sandwich ρ δ hd hd₁.le).2.1
  have hx := umegakiEntropy_le_log_of_domination ρ r (inv_pos.mpr (sub_pos.mpr hd₁))
    ((le_inv_smul_iff_of_pos (sub_pos.mpr hd₁)).mpr h1)
  have hy := umegakiEntropy_le_log_of_domination s r (inv_pos.mpr hd)
    ((le_inv_smul_iff_of_pos hd).mpr h2)
  have hz := umegakiEntropy_le_log_of_domination ρ s (c:=(Fintype.card i:ℝ)^2) (by positivity) (exteriorReference_domination ρ ρ rfl)
  rw [Real.log_inv] at hx hy
  rw [Real.log_pow] at hz
  rw [hm,exteriorReference_entropy_difference ρ hQ]
  change δ*(umegakiEntropy ρ s+((ρ.matrix-s.matrix)*Q).trace.re)+(1-δ)*umegakiEntropy ρ r+δ*umegakiEntropy s r≤_
  norm_num at hz
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hd₁.le),mul_le_mul_of_nonneg_left hy hd.le,mul_le_mul_of_nonneg_left hz hd.le]

end TFIMCKG
