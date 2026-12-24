module
public import TFIMCKG.DisorderedWorldlineKernel
public import TFIMCKG.OrderedPinnedTrotter
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
/-! Exact finite partial worldline expansion, retaining an arbitrary
exterior block as a complex trace factor. Each distinct label is a genuine
periodic longitudinal configuration trajectory. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped BigOperators Classical Topology Matrix Matrix.Norms.Operator Kronecker

section
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def disorderedMeshFactor (D : A → Matrix B B ℂ) (T : Matrix A A ℂ) : Matrix (B×A) (B×A) ℂ :=
  Matrix.blockDiagonal D * ((1 : Matrix B B ℂ) ⊗ₖ T)

theorem disorderedMeshFactor_entry (D : A → Matrix B B ℂ) (T : Matrix A A ℂ)
    (x y : B) (a b : A) :
    disorderedMeshFactor D T (x,a) (y,b)=D a x y * T a b := by
  unfold disorderedMeshFactor
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply,Matrix.kronecker_apply,Prod.fst,Prod.snd]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ]
  rw [Finset.sum_eq_single y]
  · simp
  · intro j _ hj
    simp [Matrix.one_apply,hj]
  · simp

def disorderedMeshExteriorWeight {M : ℕ} (D : A → Matrix B B ℂ)
    (w : Fin (M+1)→A) : ℂ :=
  ∑ z : Fin (M+1)→B, ∏ t, D (w t) (z t) (z (t+1))

def disorderedMeshTransverseWeight {M : ℕ} (T : Matrix A A ℂ)
    (w : Fin (M+1)→A) : ℂ :=
  ∏ t, T (w t) (w (t+1))

theorem disorderedMesh_trace_sum (M : ℕ) (D : A → Matrix B B ℂ) (T : Matrix A A ℂ) :
    (disorderedMeshFactor D T^(M+1)).trace =
      ∑ w : Fin (M+1)→A, disorderedMeshTransverseWeight T w * disorderedMeshExteriorWeight D w := by
  rw [matrix_trace_pow_eq_cyclic_sum]
  let e : (Fin (M+1) → B×A) ≃ (Fin (M+1) → A) × (Fin (M+1) → B) :=
    ⟨fun x=>(fun t=>(x t).2,fun t=>(x t).1),fun x t=>(x.2 t,x.1 t),
      fun x=>by funext t; exact Prod.eta (x t), fun _=>rfl⟩
  simp_rw [disorderedMeshExteriorWeight,Finset.mul_sum]
  rw [←Fintype.sum_prod_type (fun p : (Fin (M+1)→A) × (Fin (M+1)→B) =>
    disorderedMeshTransverseWeight T p.1 * ∏ t, D (p.1 t) (p.2 t) (p.2 (t+1)))]
  apply Fintype.sum_equiv e
  intro r
  have hD (p q : B×A) : disorderedMeshFactor D T p q=D p.2 p.1 q.1 * T p.2 q.2 := by
    rcases p with ⟨x,a⟩
    rcases q with ⟨y,b⟩
    exact disorderedMeshFactor_entry D T x y a b
  simp only [e,Equiv.coe_fn_mk,hD,Finset.prod_mul_distrib,disorderedMeshTransverseWeight]
  ring

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem disorderedMeshExterior_scalar {M : ℕ} (D : A → Matrix B B ℂ) (S : A → ℂ)
    (w : Fin (M+1)→A) :
    disorderedMeshExteriorWeight (fun a=>S a • D a) w =
      (∏ t, S (w t))*disorderedMeshExteriorWeight D w := by
  unfold disorderedMeshExteriorWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

/-- Summing the exact finite normalized path weight once per trajectory
equals one whenever the partition is nonzero. That condition follows
eventually for the actual Hermitian Gibbs state below. -/
theorem disorderedMesh_path_normalized (M : ℕ) (D : A → Matrix B B ℂ) (T : Matrix A A ℂ)
    (hZ : (disorderedMeshFactor D T^(M+1)).trace≠0) :
    (∑ w : Fin (M+1)→A,
      disorderedMeshTransverseWeight T w * disorderedMeshExteriorWeight D w /
      (disorderedMeshFactor D T^(M+1)).trace)=1 := by
  rw [←Finset.sum_div,←disorderedMesh_trace_sum,div_self hZ]

theorem disorderedMeshFactor_exp (D : A→Matrix B B ℂ) (T : Matrix (B×A) (B×A) ℂ)
    (t : ℝ) :
    exp (t • Matrix.blockDiagonal D) * exp (t • T) =
      Matrix.blockDiagonal (fun a=>exp (t • D a))* exp (t • T) := by
  rw [←Matrix.blockDiagonal_smul,Matrix.exp_blockDiagonal]
  congr 2
  funext a
  exact Pi.coe_exp (t • D) a

/-- The exact complex normalization converges at each fixed finite volume.
No assumption on the sign pattern or norm of the Hermitian matrix is used. -/
theorem disorderedMesh_partition_tendsto [Nonempty A] [Nonempty B] (A₀ A₁ : Matrix (B×A) (B×A) ℂ) :
    Tendsto (fun M : ℕ => ((exp (((M:ℝ)+1)⁻¹ • A₀) * exp (((M:ℝ)+1)⁻¹ • A₁))^(M+1)).trace)
      atTop (𝓝 (exp (A₀+A₁)).trace) := by
  exact (continuous_id.matrix_trace.continuousAt.tendsto).comp
    (tendsto_lieTrotter_exp A₀ A₁)


theorem disorderedMesh_partition_eventually_ne_zero [Nonempty A] [Nonempty B]
    (A₀ A₁ : Matrix (B×A) (B×A) ℂ) (h : (-(A₀+A₁)).IsHermitian) :
    ∀ᶠ M : ℕ in atTop,
      ((exp (((M:ℝ)+1)⁻¹ • A₀) * exp (((M:ℝ)+1)⁻¹ • A₁))^(M+1)).trace≠0 := by
  have hPt : 0 < (exp (A₀+A₁)).trace.re := by
    simpa [partitionFunction,gibbsWeight] using partitionFunction_pos (-(A₀+A₁)) h
  have ht := (Complex.continuous_re.continuousAt.tendsto.comp (disorderedMesh_partition_tendsto A₀ A₁))
  have hp := ht.eventually_const_lt hPt
  filter_upwards [hp] with M hM
  intro h0
  dsimp only [Function.comp_apply] at hM
  rw [h0,Complex.zero_re] at hM
  exact (lt_irrefl _ hM)

end
end TFIMCKG
