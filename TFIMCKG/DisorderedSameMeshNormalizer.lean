module
public import TFIMCKG.DisorderedTracePowerBlock
public import TFIMCKG.DisorderedWorldlineMesh
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
/-! Exact lower bound on the SAME signed mesh normalizer. The positive
conjugated transfer is compressed in the retained spin basis. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker Classical

variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

private theorem disordered_trace_mul_pow_rotate {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) (m : ℕ) : ((X*Y)^m).trace=((Y*X)^m).trace := by
  cases m with
  | zero => simp
  | succ m =>
    have h (k : ℕ) : (X*Y)^(k+1)=X*(Y*X)^k*Y := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,ih,pow_succ]; simp only [mul_assoc]
    rw [h m,Matrix.trace_mul_comm (X*(Y*X)^m) Y,←mul_assoc,←pow_succ']

theorem disorderedSameMesh_norm_lower (A₀ : A→Matrix E E ℂ) (hA : ∀ s,(A₀ s).PosSemidef)
    (T : Matrix A A ℂ) (hT : T.PosSemidef) (c : ℝ) (hc : 1≤c)
    (hDiag : ∀ s,T s s=(c:ℂ)) (N : ℕ) :
    (∑ s,((A₀ s)^N).trace.re)≤((disorderedMeshFactor A₀ T)^N).trace.re := by
  let S (s : A) := CFC.sqrt (A₀ s)
  let R := Matrix.blockDiagonal S
  let K := (1:Matrix E E ℂ) ⊗ₖ T
  let B := R*K*R
  have hS (s : A) : (S s).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A₀ s))).isHermitian
  have hR : Rᴴ=R := by
    unfold R
    rw [Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext (fun s=>(hS s).eq))
  have hSsq (s : A) : S s*S s=A₀ s := CFC.sqrt_mul_sqrt_self _ (hA s).nonneg
  have hRR : R*R=Matrix.blockDiagonal A₀ := by
    unfold R
    rw [←Matrix.blockDiagonal_mul]
    exact congrArg Matrix.blockDiagonal (funext hSsq)
  have hK : K.PosSemidef := Matrix.PosSemidef.one.kronecker hT
  have hB : B.PosSemidef := by
    simpa only [B,hR] using hK.conjTranspose_mul_mul_same R
  have hBlock (s : A) : Matrix.blockDiag B s=(c:ℂ) • A₀ s := by
    ext i j
    change (disorderedMeshFactor S T * Matrix.blockDiagonal S) (i,s) (j,s) =
      ((c:ℂ) • A₀ s) i j
    rw [disorderedBlockDiag_mul_right]
    simp_rw [disorderedMeshFactor_entry,hDiag,Matrix.smul_apply,smul_eq_mul]
    calc
      (∑ k : E,(S s i k*(c:ℂ))*S s k j) =
          (c:ℂ)*∑ k : E,S s i k*S s k j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _=>by ring)
      _ = _ := by rw [←Matrix.mul_apply,hSsq]
  have hTrace : (B^N).trace=((disorderedMeshFactor A₀ T)^N).trace := by
    change ((R*K*R)^N).trace=_
    rw [disordered_trace_mul_pow_rotate (R*K) R,←mul_assoc R R K,hRR]
    rfl
  exact (disorderedTracePower_scaled_block_le B hB A₀ hA c hc hBlock N).trans_eq
    (congrArg Complex.re hTrace)

end TFIMCKG
