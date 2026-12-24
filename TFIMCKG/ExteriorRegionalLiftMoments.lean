module
public import TFIMCKG.ExteriorRegionalNormalizedLift
public import TFIMCKG.ExteriorExactProjection

/-! The trace adjoint of a unital physical embedding is a true bimodule
map over the embedded matrix algebra. This transports exterior moment
matching without a dimension-dependent state or entropy estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype m] [DecidableEq m] [Nonempty m]

def exteriorRegDual (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ) (B : Matrix m m ℂ) : Matrix n n ℂ :=
  fun i j=>(E (Matrix.single j i (1:ℂ))*B).trace

theorem exterior_reg_dual_trace (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    (A*exteriorRegDual E B).trace=(E A*B).trace := by
  have h (i j : n) (c : ℂ) :
      (Matrix.single i j c*exteriorRegDual E B).trace=(E (Matrix.single i j c)*B).trace := by
    rw [Matrix.trace_single_mul,show Matrix.single i j c=c • Matrix.single i j 1 by simp [Matrix.smul_single],
      map_smul,Matrix.smul_mul,Matrix.trace_smul]
    rfl
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  conv_rhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum,Matrix.sum_mul,Matrix.trace_sum,h]

theorem exterior_reg_dual_hermitian (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    {B : Matrix m m ℂ} (hB : B.IsHermitian) : (exteriorRegDual E B).IsHermitian := by
  ext i j
  change star (E (Matrix.single i j (1:ℂ))*B).trace=(E (Matrix.single j i (1:ℂ))*B).trace
  rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hB.eq]
  have he : (E (Matrix.single i j (1:ℂ)))ᴴ=E (Matrix.single j i (1:ℂ)) := by
    change star (E (Matrix.single i j (1:ℂ)))=_
    rw [←map_star]
    congr 1
    change (Matrix.single i j (1:ℂ))ᴴ=Matrix.single j i (1:ℂ)
    simp [Matrix.conjTranspose_single]
  rw [he,Matrix.trace_mul_comm]

theorem exterior_reg_dual_left (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    exteriorRegDual E (E A*B)=A*exteriorRegDual E B := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro C
  rw [exterior_reg_dual_trace,←mul_assoc,←map_mul,←exterior_reg_dual_trace,mul_assoc]

theorem exterior_reg_dual_right (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    exteriorRegDual E (B*E A)=exteriorRegDual E B*A := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro C
  calc
    _ = (E C*(B*E A)).trace := exterior_reg_dual_trace E _ _
    _ = ((E A*E C)*B).trace := by
      rw [←mul_assoc,Matrix.trace_mul_comm (E C*B) (E A),mul_assoc]
    _ = ((A*C)*exteriorRegDual E B).trace := by rw [←map_mul,exterior_reg_dual_trace]
    _ = _ := by rw [mul_assoc,Matrix.trace_mul_comm A,←mul_assoc]

theorem exterior_reg_dual_commute (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    (A : Matrix n n ℂ) (B : Matrix m m ℂ) (h : Commute B (E A)) :
    Commute (exteriorRegDual E B) A := by
  change exteriorRegDual E B*A=A*exteriorRegDual E B
  rw [←exterior_reg_dual_right,←exterior_reg_dual_left,h.eq]

theorem exterior_reg_normalized_lift_moments
    {s a o : Type*} [Fintype s] [DecidableEq s]
    [Fintype a] [DecidableEq a] [Nonempty a] [Fintype o] [DecidableEq o] [Nonempty o]
    (D W : Finset s)
    (E : Matrix (SpinConfig D×a) (SpinConfig D×a) ℂ→⋆ₐ[ℂ]
      Matrix (SpinConfig W×o) (SpinConfig W×o) ℂ)
    (hLoc : ∀ X : SpinCutMatrix D,spinInteriorStarEmbedding D X∈spinCutAlgebra (W:Set s) →
      ∃ Y : SpinCutMatrix W,E (physicalIdleEmbedding (m:=a) X)=physicalIdleEmbedding (m:=o) Y)
    (ρ τ : FaithfulDensityMatrix (SpinConfig D×a)) (hρτ : compressedMomentsMatch D W ρ τ) :
    exteriorPartialTrace (exteriorRegNormalizedLift E τ).matrix=
      exteriorPartialTrace (exteriorRegNormalizedLift E ρ).matrix := by
  apply (exterior_compressed_moments_iff W _ _).mp
  intro V hV hExt
  have hVE : compressedExterior D W (exteriorRegDual E V) := by
    intro X hX
    obtain ⟨Y,hY⟩ := hLoc X hX
    apply exterior_reg_dual_commute
    rw [hY]
    exact hExt Y (spinEmbedInterior_mem W Y)
  have hM := hρτ (exteriorRegDual E V) (exterior_reg_dual_hermitian E hV) hVE
  rw [exterior_reg_lift_scaled,exterior_reg_lift_scaled,←smul_sub,←map_sub,Matrix.smul_mul,
    Matrix.trace_smul,←exterior_reg_dual_trace,Complex.real_smul,Complex.re_ofReal_mul,hM,mul_zero]

end TFIMCKG
