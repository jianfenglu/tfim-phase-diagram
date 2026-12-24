module

public import TFIMCKG.NewResults.Paths.Conditional
import TFIMCKG.ClassicalDirichlet

/-! Restore the original root after an exact interior replacement.
No probability of an exterior event occurs in these bounds. -/

public section
namespace TFIMCKG
open scoped Matrix

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α] {m : ℕ}

omit [DecidableEq n] in
theorem mesh_triangle (X Y Z : Matrix n n ℂ) {c d : ℝ}
    (h : ‖gaussianVectorizeEquiv n (X-Y)‖ ≤ c) (h' : ‖gaussianVectorizeEquiv n (Y-Z)‖ ≤ d) :
    ‖gaussianVectorizeEquiv n (X-Z)‖ ≤ c+d := by
  rw [← sub_add_sub_cancel X Y Z, map_add]
  exact (norm_add_le _ _).trans (add_le_add h h')

theorem signedMeshTest_smul (X : Matrix n n ℂ) (J : α → Matrix n n ℂ)
    (c : ℝ) (f : (Fin m → α) → Matrix n n ℂ) :
    signedMeshTest X J (c • f) = c • signedMeshTest X J f := by
  ext y x
  simp only [signedMeshTest, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply,
    Matrix.hadamard_apply, Finset.smul_sum, smul_mul_assoc]

theorem signedMeshTest_sub (X : Matrix n n ℂ) (J : α → Matrix n n ℂ)
    (f g : (Fin m → α) → Matrix n n ℂ) :
    signedMeshTest X J (f-g) = signedMeshTest X J f - signedMeshTest X J g := by
  ext y x
  simp [signedMeshTest, Matrix.sum_apply, sub_mul, Finset.sum_sub_distrib]

theorem signedMeshTest_change_scale (X U : Matrix n n ℂ) (J : α → Matrix n n ℂ) {d : ℝ}
    (hd : ∀ f : (Fin m → α) → Matrix n n ℂ, (∀ w y x, ‖f w y x‖ ≤ 1) →
      ‖gaussianVectorizeEquiv n (signedMeshTest X J f - signedMeshTest U J f)‖ ≤ d)
    (f : (Fin m → α) → Matrix n n ℂ) {c : ℝ} (hc : 0 < c)
    (hf : ∀ w y x, ‖f w y x‖ ≤ c) :
    ‖gaussianVectorizeEquiv n (signedMeshTest X J f - signedMeshTest U J f)‖ ≤ c*d := by
  have h : ∀ w y x, ‖(c⁻¹ • f) w y x‖ ≤ 1 := by
    intro w y x
    rw [Pi.smul_apply, Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ hc).2 (by simpa using hf w y x)
  have H := hd _ h
  rw [signedMeshTest_smul, signedMeshTest_smul, ← smul_sub, ← Complex.coe_smul, map_smul,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hc] at H
  exact H

theorem mesh_flip_isometry {L : ℕ} (i : Site L) (Y : SpinCutMatrix (Site L)) :
    ‖gaussianVectorizeEquiv _ (pauliX i * Y)‖ = ‖gaussianVectorizeEquiv _ Y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [gaussianVectorize_norm_sq, gaussianVectorize_norm_sq]
  simp only [gaussianHSNormSq, pauliX_mul_apply]
  exact classical_flip_sum i fun y => ∑ x, ‖Y y x‖ ^ 2

/-- Estimated version of the endpoint identity. The first term uses the
same energy error for both the unmarked sum and the conditional ratio.
The second term sees only the variation of the original signed functional. -/
theorem signedMeshTest_flip_error {L : ℕ} (i : Site L) (R U : SpinCutMatrix (Site L))
    (J : α → SpinCutMatrix (Site L)) (F : SpinCutMatrix (Site L))
    (f : (Fin m → α) → SpinCutMatrix (Site L)) {d c e : ℝ}
    (hd : ∀ t : (Fin m → α) → SpinCutMatrix (Site L), (∀ w y x, ‖t w y x‖ ≤ 1) →
      ‖gaussianVectorizeEquiv _ (signedMeshTest R J t - signedMeshTest U J t)‖ ≤ d)
    (hc : 0 < c) (hf : ∀ w y x, ‖f w y x‖ ≤ c)
    (he : 0 < e) (he' : ∀ w y x, ‖f w y x - F y x‖ ≤ e)
    (hflip : pauliX i * ((U * ∑ a, J a)^m) = signedMeshTest U J f) :
    let Y := (R * ∑ a, J a)^m
    ‖gaussianVectorizeEquiv _ (pauliX i * Y - F ⊙ Y)‖ ≤
      (1+c)*d + e * signedMeshVariation m R J := by
  intro Y
  refine mesh_triangle _ (signedMeshTest R J f) _ ?_ ?_
  · rw [add_mul, one_mul]
    refine mesh_triangle _ (signedMeshTest U J f) _ ?_ ?_
    · rw [← hflip, ← mul_sub, mesh_flip_isometry]
      have H := hd (fun _ => Matrix.of fun _ _ => 1) (by simp)
      rw [signedMeshTest_total, signedMeshTest_total] at H
      exact H
    · rw [← neg_sub, map_neg, norm_neg]
      exact signedMeshTest_change_scale R U J hd f hc hf
  · have H := signedMeshTest_scaled R J (f - fun _ => F) he he'
    rw [signedMeshTest_sub, signedMeshTest_constant] at H
    exact H

theorem signedMeshTest_return {L N : ℕ} (b : Boundary) {S A B : Finset (Site L)}
    (K g h : ℝ) (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (hA : A ⊆ S) (hB : Disjoint B S)
    (hsep : ∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ B)
    (R U E : SpinCutMatrix (Site L)) (V : SpinCutMatrix (SpinOutside S))
    (hV : U * E = spinEmbedExterior S V) {d e : ℝ}
    (hd : ∀ t : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L), (∀ w y x, ‖t w y x‖ ≤ 1) →
      let J := meshMark A E (meshSlice L b K g h)
      ‖gaussianVectorizeEquiv _ (signedMeshTest R J t - signedMeshTest U J t)‖ ≤ d)
    (he : ∀ t : (Fin m → MeshRecord B N) → SpinCutMatrix (Site L), (∀ w y x, ‖t w y x‖ ≤ 1) →
      let J := meshMark B E (meshSlice L b K g h)
      ‖gaussianVectorizeEquiv _ (signedMeshTest R J t - signedMeshTest U J t)‖ ≤ e)
    (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L)) (hf : ∀ w y x, ‖f w y x‖ ≤ 1) :
    let T := meshSlice L b K g h
    ‖gaussianVectorizeEquiv _ (signedMeshTest R (meshMark A E T) f -
      signedMeshTest R (meshMark B E T) (meshConditional b K g h hA f))‖ ≤ d+e := by
  intro T
  refine mesh_triangle _ _ _ (hd f hf) ?_
  rw [signedMeshTest_conditional b K g h hg hh hm hN hA hB hsep U E V hV,
    ← neg_sub, map_neg, norm_neg]
  exact he _ (meshConditional_norm b K g h hg hh hm hN hA f hf)

end TFIMCKG
