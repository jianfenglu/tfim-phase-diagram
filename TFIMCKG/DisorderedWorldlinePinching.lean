module
public import TFIMCKG.DisorderedWorldlinePhysical
public import TFIMCKG.EntropyKlein
/-! Sharp trace normalization after deleting the selected transverse
field. The proof uses Gibbs relative entropy rather than a separate
matrix-convexity or pinching postulate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder Kronecker Classical

theorem disordered_trace_block_mul_offblock_zero {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (D : A→Matrix B B ℂ) (T : Matrix A A ℂ)
    (hT : ∀ a,T a a=0) :
    (Matrix.blockDiagonal D * ((1 : Matrix B B ℂ) ⊗ₖ T)).trace=0 := by
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_eq_zero
  intro i _
  rcases i with ⟨x,a⟩
  rw [←disorderedMeshFactor,disorderedMeshFactor_entry,hT,mul_zero]

theorem disordered_block_partition_le {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    (D : A→Matrix B B ℂ) (T : Matrix A A ℂ) (hT0 : ∀ a,T a a=0)
    (hD : (-(Matrix.blockDiagonal D)).IsHermitian)
    (hH : (-(Matrix.blockDiagonal D + (1 : Matrix B B ℂ) ⊗ₖ T)).IsHermitian) :
    partitionFunction (-(Matrix.blockDiagonal D)) ≤
      partitionFunction (-(Matrix.blockDiagonal D + (1 : Matrix B B ℂ) ⊗ₖ T)) := by
  let H₀ := -(Matrix.blockDiagonal D)
  let H := -(Matrix.blockDiagonal D + (1 : Matrix B B ℂ) ⊗ₖ T)
  let ρ := gibbsDensity H₀ hD
  let σ := gibbsDensity H hH
  have htr : (ρ.matrix * ((1 : Matrix B B ℂ) ⊗ₖ T)).trace=0 := by
    change (((partitionFunction H₀)⁻¹ • exp (-H₀)) * ((1 : Matrix B B ℂ) ⊗ₖ T)).trace=0
    simp only [H₀,neg_neg,Matrix.exp_blockDiagonal,Matrix.smul_mul,Matrix.trace_smul]
    rw [disordered_trace_block_mul_offblock_zero _ _ hT0,smul_zero]
  have htrH : (ρ.matrix*H).trace.re=(ρ.matrix*H₀).trace.re := by
    unfold H H₀
    simp only [neg_add,mul_add,Matrix.trace_add,mul_neg,Matrix.trace_neg,htr,neg_zero,add_zero]
  have hEntropy := umegakiEntropy_nonneg ρ σ
  have hDlog := umegakiEntropy_gibbsDensity ρ H₀ hD
  rw [show gibbsDensity H₀ hD=ρ from rfl,umegakiEntropy_self] at hDlog
  change 0≤umegakiEntropy ρ (gibbsDensity H hH) at hEntropy
  rw [umegakiEntropy_gibbsDensity,htrH] at hEntropy
  apply (Real.log_le_log_iff (partitionFunction_pos _ hD) (partitionFunction_pos _ hH)).mp
  linarith only [hEntropy,hDlog]

theorem disordered_meshFlip_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℝ) (a : SpinConfig ι) : disorderedMeshFlip ι g a a=0 := by
  unfold disorderedMeshFlip
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,pauliX]
  rw [Finset.sum_eq_zero]
  · exact mul_zero _
  · intro x _
    have h : a≠flip x a := (flip_ne_self x a).symm
    simp [h]

end TFIMCKG
