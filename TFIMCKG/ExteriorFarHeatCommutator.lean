module
public import TFIMCKG.ExteriorDoubledCutEnvelope
public import Mathlib.Analysis.Calculus.MeanValue

/-! Contractive Duhamel passage from the far-generator commutator to the
actual regional heat commutator. Unlike comparing full generators no
upper bound on the volume-dependent generator norm enters this step. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set NormedSpace
open scoped Matrix Matrix.Norms.L2Operator

theorem exterior_far_contractive_exp_commutator {E : Type*}
    [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (G A : E) (t : ℝ) (ht : 0≤t)
    (hG : ∀s∈Icc 0 t,‖exp (s • G)‖≤1) :
    ‖A*exp (t • G)-exp (t • G)*A‖≤t*‖G*A-A*G‖ := by
  let f (s : ℝ) := exp (s • G)*A*exp ((t-s) • G)
  let df (s : ℝ) := exp (s • G)*(G*A-A*G)*exp ((t-s) • G)
  have hder (s : ℝ) : HasDerivAt f (df s) s := by
    have h₁ := (hasDerivAt_exp_smul_const G s).mul_const A
    have h₂ := (hasDerivAt_exp_smul_const' G (t-s)).scomp s
      ((hasDerivAt_id s).const_sub t)
    convert h₁.mul h₂ using 1
    · rfl
    · simp only [df,Function.comp_apply,zero_sub,one_smul,neg_smul,neg_mul,mul_neg,
        sub_mul,mul_sub,mul_assoc]
      abel
  have hbound (s : ℝ) (hs : s∈Ico 0 t) : ‖df s‖≤‖G*A-A*G‖ := by
    have h1 := hG s (mem_Icc_of_Ico hs)
    have h2 := hG (t-s) ⟨sub_nonneg.mpr hs.2.le,sub_le_self _ hs.1⟩
    calc
      _ ≤ (‖exp (s • G)‖*‖G*A-A*G‖)*‖exp ((t-s) • G)‖ :=
        (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
      _ ≤ 1*‖G*A-A*G‖*1 := by gcongr
      _ = _ := by simp
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s∈Icc (0:ℝ) t)=>(hder s).hasDerivWithinAt) hbound t ⟨ht,le_rfl⟩
  rw [norm_sub_rev]
  rw [mul_comm t ‖G*A-A*G‖]
  simpa [f] using h

variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

theorem exterior_far_regional_heat_commutator {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (hn : ∀i,‖p i‖≤1)
    (A : EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n))
    (t ε : ℝ) (ht : 0≤t) :
    let G := (gaussianVectorGenerator hQ p).toContinuousLinearMap
    ‖G*A-A*G‖≤ε →
    let P := exteriorDoubledHeatEuclidean hQ p t
    ‖A*P-P*A‖≤t*ε := by
  intro G h P
  unfold P
  rw [exterior_doubled_heat_eq_generator_exp]
  exact (exterior_far_contractive_exp_commutator G A t ht
    (fun s hs=>exterior_doubled_generator_semigroup_contraction hQ p hp hn s hs.1)).trans
      (mul_le_mul_of_nonneg_left h ht)

end TFIMCKG
