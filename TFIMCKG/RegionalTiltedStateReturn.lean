module
public import TFIMCKG.RegionalFarFieldComparison
public import TFIMCKG.PhysicalSemigroupTraceDual

/-! The comparison on the true state semigroup and the tilted Gibbs state
used as the local equilibrium comparison in Lemma 5.8. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder MatrixOrder
universe uAnc

/-- Joint-state trace-norm estimate on every physical representation
(including any idle reference), with no faithfulness or positivity
needed for the first estimate. The tilted Gibbs input is exactly fixed
under its own channel, yielding a small return error for the original. -/
theorem tfimRegional_tilted_state_return (K g : ℝ) :
    ∃ θ C : ℝ,0<θ ∧ θ≤1 ∧ 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (B : Finset (Site L)) (r : ℕ),0<r →
    ∀ {m : Type uAnc} [Fintype m] [DecidableEq m] [Nonempty m]
      (E : SpinCutMatrix (Site L) →⋆ₐ[ℂ] Matrix m m ℂ), Function.Injective E →
    ∀ (V : Matrix m m ℂ) (hV : V.IsHermitian),
    (∀x∈B,∀A∈spinCutAlgebra (spinLightConeBall b x r : Set (Site L)), Commute V (E A)) →
    let H := physicalEmbedding_hermitian E (hamiltonian_isHermitian L b K g)
    let p (i : B×Fin 3) := E (pauliProposals L (i.1.1,i.2))
    let γ := gibbsState (E (hamiltonian L b K g)+V) (H.add hV)
    ∀t : ℝ,0≤t →
    let d := t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))
    (∀X, matrixTraceNorm (gaussianStateEvolution (H.add hV) p t X-gaussianStateEvolution H p t X) ≤
      d*matrixTraceNorm X) ∧
    matrixTraceNorm (gaussianStateEvolution H p t γ-γ) ≤ d := by
  obtain ⟨θ,C,hθ,hle,hC,hh⟩ := tfimRegional_far_field_comparison.{uAnc} K g
  refine ⟨θ,C,hθ,hle,hC,?_⟩
  intro L b B r hr m _ _ _ E he V hV hf H p γ t ht d
  have hp (a : B×Fin 3) : (p a).IsHermitian := physicalEmbedding_hermitian E (pauliProposals_isHermitian L _)
  have hΦ := (hh L b B r hr E he V hV hf).2 t ht
  constructor
  · intro X
    exact (gaussianStateEvolution_trace_norm_diff (H.add hV) H p hp t X).trans
      (mul_le_mul_of_nonneg_right hΦ (norm_nonneg _))
  · have h := gaussianStateEvolution_trace_norm_diff H (H.add hV) p hp t γ
    dsimp only at h
    rw [gaussianStateEvolution_gibbs (H.add hV) p hp t, norm_sub_rev, matrixTraceNorm_posSemidef_one
      (gibbsState_posDef _ (H.add hV)).posSemidef (gibbsState_trace _ (H.add hV)),mul_one] at h
    exact h.trans hΦ

end TFIMCKG
