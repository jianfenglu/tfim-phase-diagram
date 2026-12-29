module
public import TFIMCKG.Unconditional.Gross.Weyl
public import TFIMCKG.GaussianSpectral

/-! Hilbert–Schmidt fourth moments from the convolution of two Pauli
expansions. Complex coefficients and non-Hermitian matrices are allowed. -/

public section
namespace TFIMCKG.Gross
open scoped Matrix BigOperators
variable {n κ : Type*} [Fintype n] [Fintype κ]

theorem synthesis_norm (M : κ → Matrix n n ℂ)
    (B : OrthonormalBasis κ ℂ (EuclideanSpace ℂ (n × n)))
    (he : ∀ x, gaussianVectorizeEquiv n (M x) = B x) (v : κ → ℂ) :
    ‖gaussianVectorizeEquiv n (∑ x, v x • M x)‖^2 = ∑ x, ‖v x‖^2 := by
  rw [map_sum]
  simp only [map_smul, he]
  let u : EuclideanSpace ℂ κ := WithLp.toLp 2 v
  change ‖∑ x, u x • B x‖^2 = _
  rw [B.sum_repr_symm, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]

private theorem gram_expansion (M : κ → Matrix n n ℂ) (v : κ → ℂ) :
    let X := ∑ x, v x • M x
    Xᴴ * X = ∑ x, ∑ y, (star (v x) * v y) • ((M x)ᴴ * M y) := by
  dsimp only
  rw [Matrix.conjTranspose_sum, Finset.sum_mul]
  simp only [Matrix.conjTranspose_smul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm _ (star _)]

private theorem gram_term (X Y Z : Matrix n n ℂ) (w : EuclideanSpace ℂ (n × n))
    (a b c : ℂ) (he : Xᴴ * Y = c • Z) :
    ‖inner ℂ (gaussianVectorizeEquiv n ((star a * b) • (Xᴴ * Y))) w‖ =
      ‖c‖ * (‖a‖ * ‖b‖ * ‖inner ℂ (gaussianVectorizeEquiv n Z) w‖) := by
  rw [he, smul_smul, map_smul, inner_smul_left]
  simp only [norm_mul, RCLike.norm_conj, norm_star]
  ring

private theorem gram_pairing (M : κ → Matrix n n ℂ) (v : κ → ℂ)
    (w : EuclideanSpace ℂ (n × n)) (add : κ → κ → κ) (scale : ℝ)
    (hp : ∀ x y, ∃ c : ℂ, ‖c‖ = scale ∧ (M x)ᴴ * M y = c • M (add x y)) :
    let X := ∑ x, v x • M x
    ‖inner ℂ (gaussianVectorizeEquiv n (Xᴴ * X)) w‖ ≤
    scale * ∑ x, ∑ y, ‖v x‖ * ‖v y‖ *
      ‖inner ℂ (gaussianVectorizeEquiv n (M (add x y))) w‖ := by
  dsimp only
  rw [gram_expansion, map_sum, sum_inner, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [map_sum, sum_inner, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  obtain ⟨c,hc,h⟩ := hp x y
  exact (gram_term _ _ _ _ _ _ _ h).trans (by rw [hc]) |>.le

/-- Fourth moment estimate for a scaled unitary error basis whose adjoint
products agree with bitwise addition up to phase and the basis scale. -/
theorem gram_bound {s : Type*} [Fintype s] [DecidableEq s]
    (M : SpinConfig s × SpinConfig s → Matrix n n ℂ)
    (B : OrthonormalBasis (SpinConfig s × SpinConfig s) ℂ (EuclideanSpace ℂ (n × n)))
    (he : ∀ x, gaussianVectorizeEquiv n (M x) = B x)
    {scale : ℝ} (hs : 0 ≤ scale)
    (hp : ∀ x y, ∃ c : ℂ, ‖c‖ = scale ∧ (M x)ᴴ * M y =
      c • M (exteriorSpinXor x.1 y.1, exteriorSpinXor x.2 y.2))
    (v : SpinConfig s × SpinConfig s → ℂ)
    (hw : ∑ x, (bitWeight x.1 * bitWeight x.2) * ‖v x‖ ^ 2 ≤ 1) :
    let X := ∑ x, v x • M x
    ‖gaussianVectorizeEquiv n (Xᴴ * X)‖ ≤ scale := by
  intro X
  let w := gaussianVectorizeEquiv n (Xᴴ * X)
  let c x := ‖inner ℂ (B x) w‖
  have hpair : ‖w‖^2 ≤ scale * ∑ x, ∑ y, ‖v x‖ * ‖v y‖ *
      c (exteriorSpinXor x.1 y.1, exteriorSpinXor x.2 y.2) := by
    have h := gram_pairing M v w
      (fun x y => (exteriorSpinXor x.1 y.1, exteriorSpinXor x.2 y.2)) scale hp
    simp only [he] at h
    exact (show ‖w‖^2 ≤ ‖inner ℂ w w‖ by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]).trans h
  have hc : (∑ x, c x ^ 2) = ‖w‖^2 := B.sum_sq_norm_inner_right w
  have hconv := weyl_convolution (fun x => ‖v x‖) (fun x => ‖v x‖) c
  have hw0 : 0 ≤ ∑ x, (bitWeight x.1 * bitWeight x.2) * ‖v x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (bitWeight_nonneg _) (bitWeight_nonneg _)) (sq_nonneg _)
  rw [hc, Real.sqrt_sq (norm_nonneg _), Real.mul_self_sqrt hw0] at hconv
  have h := hpair.trans (mul_le_mul_of_nonneg_left
    (hconv.trans (mul_le_of_le_one_left (norm_nonneg _) hw)) hs)
  rcases (norm_nonneg w).eq_or_lt with h0|hpos
  · exact h0.symm.le.trans hs
  · rw [sq] at h
    exact le_of_mul_le_mul_right h hpos

end TFIMCKG.Gross
