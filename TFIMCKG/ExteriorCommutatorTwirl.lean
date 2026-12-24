module
public import TFIMCKG.ExteriorMixtureEnergy

/-! Finite matrix-unit averaging of a weighted commutator. The polynomial
loss here is in the *interior Hilbert-space dimension* only, and hence
is absorbed by the local exponential in (4.1). This elementary alternative
to the Haar integral works in the original joint register. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {n i o : Type*} [Fintype n] [DecidableEq n] [Fintype i] [DecidableEq i] [Nonempty i]
  [Fintype o] [DecidableEq o] [Nonempty o]

open scoped Matrix.Norms.Frobenius in
theorem cutHS_real_smul (c : ℝ) (X : Matrix n n ℂ) : cutHSNorm (c • X)=|c| * cutHSNorm X :=
  norm_smul c X

open scoped Matrix.Norms.Frobenius in
theorem cutHS_finite_sum {a : Type*} [Fintype a] (X : a→Matrix n n ℂ) :
    cutHSNorm (∑j,X j)≤∑j,cutHSNorm (X j) := norm_sum_le _ _

theorem interior_matrix_unit_norm_le (j k : i) : ‖Matrix.single j k (1:ℂ)‖≤1 := by
  let e := Matrix.single j k (1:ℂ)
  have h := opNorm_le_gaussianVectorize e
  have hsq : ‖gaussianVectorizeEquiv i e‖^2=1 := by
    rw [gaussianVectorize_norm_sq,←Complex.ofReal_re (gaussianHSNormSq e),←trace_conjTranspose_mul_eq_gaussianHSNormSq]
    simp [e]
  exact h.trans <| (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq.le)

def exteriorAverage (L : Matrix (i×o) (i×o) ℂ) : Matrix (i×o) (i×o) ℂ :=
  (Fintype.card i:ℝ)⁻¹ • ((1:Matrix i i ℂ)⊗ₖ exteriorPartialTrace L)

theorem exteriorAverage_weighted_error (L Y : Matrix (i×o) (i×o) ℂ) {b : ℝ}
    (hc : ∀X : Matrix i i ℂ, ‖X‖≤1 → cutHSNorm ((L*physicalIdleEmbedding X-physicalIdleEmbedding X*L)*Y)≤b)
    (V : Matrix i i ℂ) (hV : ‖V‖≤1) :
    cutHSNorm (((L-exteriorAverage L)*physicalIdleEmbedding V)*Y)≤
      2*(Fintype.card i:ℝ)*b := by
  let E := physicalIdleEmbedding (n:=i) (m:=o)
  let e (j k:i) := Matrix.single j k (1:ℂ)
  let P (j k:i) := E (e j k)
  let d := (Fintype.card i:ℝ)
  have hd : 0<d := by dsimp [d]; positivity
  have he (j k:i) : ‖e j k‖≤1 := interior_matrix_unit_norm_le ..
  have en (j k:i) : ‖P j k‖≤1 := by
    rw [show ‖P j k‖=‖e j k‖ from NonUnitalStarAlgHom.norm_map E physicalIdleEmbedding_injective _]
    exact he j k
  have hs (j k:i) : (P j k)ᴴ=P k j := by
    change star (E (e j k))=E (e k j)
    rw [← map_star]
    simp [e,Matrix.star_eq_conjTranspose]
  have em (j k:i) : e k j*e j k=e k k := by simp [e]
  have eg : (∑j:i,∑k:i,(P j k)ᴴ*P j k)=d • (1:Matrix (i×o) (i×o) ℂ) := by
    simp only [hs,P,←map_mul,em,←map_sum,show ∑k:i,e k k=1 from Matrix.sum_single_one,map_one,Finset.sum_const,Finset.card_univ,d,Nat.cast_smul_eq_nsmul]
  have pbound (j k:i) : cutHSNorm (((L*(P j k)ᴴ*P j k-(P j k)ᴴ*L*P j k)*E V)*Y)≤2*b := by
    let N := e j k*V
    have hN : ‖N‖≤1 := (norm_mul_le ..).trans ((mul_le_mul (he j k) hV (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hMN : ‖e k j*N‖≤1 := (norm_mul_le ..).trans ((mul_le_mul (he k j) hN (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have h0 := hc (e k j*N) hMN
    have h1 := hc N hN
    let D := fun X : Matrix i i ℂ => (L*E X-E X*L)*Y
    have hh : (((L*(P j k)ᴴ*P j k-(P j k)ᴴ*L*P j k)*E V)*Y)=D (e k j*N)-P k j*D N := by
      rw [hs]; dsimp only [N,D,P];simp only [map_mul];noncomm_ring
    rw [hh]
    have hh' := (cutHSNorm_mul_left (P k j) (D N)).trans
      ((mul_le_mul_of_nonneg_right (en k j) (cutHSNorm_nonneg _)).trans_eq (one_mul _))
    exact (cutHSNorm_sub_le ..).trans ((add_le_add h0 (hh'.trans h1)).trans_eq (by ring))
  let B (j k:i) := (((L*(P j k)ᴴ*P j k-(P j k)ᴴ*L*P j k)*E V)*Y)
  have hid : (((L-exteriorAverage L)*E V)*Y)=d⁻¹ • ∑j:i,∑k:i,B j k := by
    have heavg : exteriorAverage L=d⁻¹ • ∑j:i,∑k:i,(P j k)ᴴ*L*P j k := by
      unfold exteriorAverage
      rw [←exteriorGram_eq_partial]
      rfl
    have hl : L=d⁻¹ • ∑j:i,∑k:i,L*(P j k)ᴴ*P j k := by
      simp only [mul_assoc,←Finset.mul_sum,eg,Matrix.mul_smul,mul_one,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
    conv_lhs => lhs;lhs;lhs;rw [hl]
    rw [heavg,←smul_sub,Matrix.smul_mul,Matrix.smul_mul]
    simp only [B,←Finset.sum_sub_distrib,Finset.sum_mul]
  change cutHSNorm (((L-exteriorAverage L)*E V)*Y)≤_
  rw [hid,cutHS_real_smul,abs_of_pos (inv_pos.mpr hd)]
  have hh : cutHSNorm (∑j:i,∑k:i,B j k)≤∑_j:i,∑_k:i,2*b :=
    (cutHS_finite_sum _).trans <| Finset.sum_le_sum fun j _=>(cutHS_finite_sum _).trans (Finset.sum_le_sum fun k _=>pbound j k)
  apply (mul_le_mul_of_nonneg_left hh (inv_pos.mpr hd).le).trans
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change d⁻¹*(d*(d*(2*b)))≤2*d*b
  rw [←mul_assoc d⁻¹,inv_mul_cancel₀ hd.ne',one_mul];ring_nf;exact le_rfl

end TFIMCKG
