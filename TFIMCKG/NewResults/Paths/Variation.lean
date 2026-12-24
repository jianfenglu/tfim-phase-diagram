module

public import TFIMCKG.NewResults.Paths.Refine

/-! Variation of a signed finite path table. A test may depend jointly
on the entire fragmented record and the two full endpoint configurations. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator

variable {n α β : Type*} [Fintype n] [DecidableEq n] [Fintype α] [Fintype β] {m : ℕ}

def signedMeshVariation (m : ℕ) (X : Matrix n n ℂ) (J : α → Matrix n n ℂ) : ℝ :=
  sSup {u | ∃ f : (Fin m → α) → Matrix n n ℂ, (∀ w y x, ‖f w y x‖ ≤ 1) ∧
    u = ‖gaussianVectorizeEquiv n (signedMeshTest X J f)‖}

theorem signedMeshVariation_le (X : Matrix n n ℂ) (J : α → Matrix n n ℂ) {c : ℝ}
    (h : ∀ f : (Fin m → α) → Matrix n n ℂ, (∀ w y x, ‖f w y x‖ ≤ 1) →
      ‖gaussianVectorizeEquiv n (signedMeshTest X J f)‖ ≤ c) :
    signedMeshVariation m X J ≤ c := by
  refine csSup_le ⟨_, 0, by simp, rfl⟩ ?_
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

theorem signedMeshTest_le_variation (X : Matrix n n ℂ) (J : α → Matrix n n ℂ)
    (f : (Fin m → α) → Matrix n n ℂ) (hf : ∀ w y x, ‖f w y x‖ ≤ 1) :
    ‖gaussianVectorizeEquiv n (signedMeshTest X J f)‖ ≤ signedMeshVariation m X J := by
  refine le_csSup ?_ ⟨f,hf,rfl⟩
  refine ⟨∑ w : Fin m → α,
    ‖gaussianVectorizeEquiv n (signedSegmentProduct X (List.ofFn (J ∘ w)))‖,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  rw [signedMeshTest, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  simpa only [one_mul] using gaussianVectorize_hadamard_le (g w)
    (signedSegmentProduct X (List.ofFn (J ∘ w))) zero_le_one (hg w)

theorem signedMeshVariation_crude (hm : 0 < m) (X : Matrix n n ℂ) (J : α → Matrix n n ℂ)
    {M : ℝ} (hx : schattenEven m X ≤ M) :
    signedMeshVariation m X J ≤ M^m * (∑ a, ‖J a‖)^m :=
  signedMeshVariation_le X J (fun f hf => signedMeshTest_le hm X J f hf hx)

theorem signedMeshVariation_mono [DecidableEq β] (m : ℕ) (X : Matrix n n ℂ)
    (J : α → Matrix n n ℂ) (π : α → β) :
    signedMeshVariation m X (fun b => ∑ a with π a = b, J a) ≤ signedMeshVariation m X J := by
  refine signedMeshVariation_le _ _ fun f hf => ?_
  rw [← signedMeshTest_refine]
  exact signedMeshTest_le_variation X J _ fun w => hf (π ∘ w)

theorem signedMeshVariation_lower (m : ℕ) (X : Matrix n n ℂ) (J : α → Matrix n n ℂ) :
    ‖gaussianVectorizeEquiv n ((X * ∑ a, J a)^m)‖ ≤ signedMeshVariation m X J := by
  rw [← signedMeshTest_total]
  exact signedMeshTest_le_variation X J _ (by simp)

theorem signedMeshVariation_empty [Unique α] (m : ℕ) (X : Matrix n n ℂ) (J : α → Matrix n n ℂ) :
    signedMeshVariation m X J = ‖gaussianVectorizeEquiv n ((X * ∑ a, J a)^m)‖ := by
  refine le_antisymm (signedMeshVariation_le X J fun f hf => ?_)
    (signedMeshVariation_lower m X J)
  have he : f = fun _ => f default := funext fun w => congrArg f (Subsingleton.elim w _)
  rw [he, signedMeshTest_constant]
  simpa only [one_mul] using gaussianVectorize_hadamard_le (f default)
    ((X * ∑ a, J a)^m) zero_le_one (hf default)

theorem signedMeshTest_scaled (X : Matrix n n ℂ) (J : α → Matrix n n ℂ)
    (f : (Fin m → α) → Matrix n n ℂ) {c : ℝ} (hc : 0 < c)
    (hf : ∀ w y x, ‖f w y x‖ ≤ c) :
    ‖gaussianVectorizeEquiv n (signedMeshTest X J f)‖ ≤ c * signedMeshVariation m X J := by
  let g := fun w => (c⁻¹ : ℝ) • f w
  have hg : ∀ w y x, ‖g w y x‖ ≤ 1 := by
    intro w y x
    simp only [g, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    exact (inv_mul_le_iff₀ hc).2 (by simpa using hf w y x)
  have h : signedMeshTest X J f = c • signedMeshTest X J g := by
    ext y x
    simp only [signedMeshTest, Matrix.sum_apply, Matrix.smul_apply, g, Matrix.hadamard_apply,
      Finset.smul_sum, ← smul_mul_assoc, smul_inv_smul₀ hc.ne']
  rw [h, ← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left (signedMeshTest_le_variation X J g hg) hc.le

end TFIMCKG
