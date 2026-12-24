module
public import TFIMCKG.DisorderedTracePowerMatrix
/-! Spectral trace Jensen on the compressions selected by the real
retained-site fibre, with no discarded nonconstant path terms. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix ComplexOrder Classical

variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

theorem disorderedBlockDiag_mul_left (H : A→Matrix E E ℂ)
    (B : Matrix (E×A) (E×A) ℂ) (i j : E) (s t : A) :
    (Matrix.blockDiagonal H * B) (i,s) (j,t) =
      ∑ k : E, H s i k * B (k,s) (j,t) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.blockDiagonal_apply,ite_mul,eq_comm]

theorem disorderedBlockDiag_mul_right (B : Matrix (E×A) (E×A) ℂ)
    (H : A→Matrix E E ℂ) (i j : E) (s t : A) :
    (B * Matrix.blockDiagonal H) (i,s) (j,t) =
      ∑ k : E, B (i,s) (k,t)*H t k j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.blockDiagonal_apply,mul_ite,eq_comm]

theorem disorderedBlockDiagonal_compression
    (B : Matrix (E×A) (E×A) ℂ) (U : A→Matrix E E ℂ) (s : A) (i j : E) :
    ((Matrix.blockDiagonal U)ᴴ*B*Matrix.blockDiagonal U) (i,s) (j,s) =
      ((U s)ᴴ*(Matrix.blockDiag B s)*U s) i j := by
  rw [Matrix.blockDiagonal_conjTranspose,disorderedBlockDiag_mul_right]
  conv_rhs => rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [disorderedBlockDiag_mul_left,Matrix.mul_apply]
  rfl

theorem disorderedTracePower_block_le (B : Matrix (E×A) (E×A) ℂ) (hB : B.PosSemidef)
    (hBlock : ∀ s,(Matrix.blockDiag B s).IsHermitian) (M : ℕ) :
    (∑ s,((Matrix.blockDiag B s)^M).trace.re)≤(B^M).trace.re := by
  let U (s : A) : Matrix E E ℂ := (hBlock s).eigenvectorUnitary
  have hUl (s : A) : (U s)ᴴ*U s=1 := Unitary.coe_star_mul_self (hBlock s).eigenvectorUnitary
  have hUr (s : A) : U s*(U s)ᴴ=1 := Unitary.coe_mul_star_self (hBlock s).eigenvectorUnitary
  let W := Matrix.blockDiagonal U
  have hWl : Wᴴ*W=1 := by
    unfold W
    rw [Matrix.blockDiagonal_conjTranspose,←Matrix.blockDiagonal_mul,
      show (fun s=>(U s)ᴴ*U s)=(1:A→Matrix E E ℂ) from funext hUl,Matrix.blockDiagonal_one]
  have hWr : W*Wᴴ=1 := by
    unfold W
    rw [Matrix.blockDiagonal_conjTranspose,←Matrix.blockDiagonal_mul,
      show (fun s=>U s*(U s)ᴴ)=(1:A→Matrix E E ℂ) from funext hUr,Matrix.blockDiagonal_one]
  apply le_trans _ (disorderedTracePower_unitary_diagonal_le B W hB hWl hWr M)
  apply le_of_eq
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [disorderedTracePower_spectrum _ (hBlock s)]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ((Wᴴ*B*W) (i,s) (i,s)).re=(hBlock s).eigenvalues i from ?_]
  dsimp [W]
  rw [disorderedBlockDiagonal_compression]
  have hDiag : (U s)ᴴ*Matrix.blockDiag B s*U s =
      Matrix.diagonal (fun j=>((hBlock s).eigenvalues j:ℂ)) := by
    let D := Matrix.diagonal (fun j=>((hBlock s).eigenvalues j:ℂ))
    have hSpec : Matrix.blockDiag B s=U s*D*(U s)ᴴ := (hBlock s).spectral_theorem
    calc
      (U s)ᴴ*Matrix.blockDiag B s*U s = (U s)ᴴ*(U s*D*(U s)ᴴ)*U s := by rw [←hSpec]
      _ = ((U s)ᴴ*U s)*D*((U s)ᴴ*U s) := by noncomm_ring
      _ = D := by rw [hUl,one_mul,mul_one]
  rw [hDiag,Matrix.diagonal_apply_eq,Complex.ofReal_re]

theorem disorderedTracePower_scaled_block_le (B : Matrix (E×A) (E×A) ℂ)
    (hB : B.PosSemidef) (A₀ : A→Matrix E E ℂ) (hA : ∀ s,(A₀ s).PosSemidef)
    (c : ℝ) (hc : 1≤c)
    (hBlock : ∀ s,Matrix.blockDiag B s=(c:ℂ) • A₀ s) (M : ℕ) :
    (∑ s,((A₀ s)^M).trace.re)≤(B^M).trace.re := by
  have hH (s : A) : (Matrix.blockDiag B s).IsHermitian := by
    rw [hBlock]
    exact (hA s).isHermitian.smul (by simp [IsSelfAdjoint])
  apply le_trans _ (disorderedTracePower_block_le B hB hH M)
  apply Finset.sum_le_sum
  intro s _
  rw [hBlock,smul_pow,Matrix.trace_smul,smul_eq_mul,←Complex.ofReal_pow,Complex.re_ofReal_mul]
  refine le_mul_of_one_le_left ?_ (one_le_pow₀ hc)
  rw [disorderedTracePower_spectrum _ (hA s).isHermitian M]
  exact Finset.sum_nonneg (fun j _=>pow_nonneg ((hA s).eigenvalues_nonneg j) M)

end TFIMCKG
