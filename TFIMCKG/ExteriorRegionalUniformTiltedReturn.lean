module
public import TFIMCKG.ExteriorRegionalUniformAmbientCut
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
theorem exterior_regional_uniform_tilted_state_return (M : ℝ) (hM : 0≤M) :
    ∃ θ C : ℝ,0<θ ∧ θ≤1 ∧ 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (B : Finset (Site L)) (r : ℕ),0<r →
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
  obtain ⟨C,c,hC,hc,hCut⟩ := exterior_regional_uniform_ambient_cut.{uAnc} M hM
  let θ := min c 1
  have hθ : 0<θ := lt_min hc zero_lt_one
  have hθc : θ≤c := min_le_left .. 
  have hθ1 : θ≤1 := min_le_right ..
  refine ⟨θ,2*C,hθ,hθ1,by positivity,?_⟩
  intro K g hKg L b B r hr m _ _ _ E he V hV hf H p γ t ht d
  let S := exteriorCommonCollar b B r
  have hs (y : Site L) (hy : y∈B) :
      spinLightConeBall b y (r+1)⊆S := exterior_ball_subset_common_collar b B r y hy
  have hp (a : B×Fin 3) : (p a).IsHermitian := physicalEmbedding_hermitian E (pauliProposals_isHermitian L _)
  let F (h : (E (hamiltonian L b K g)+V).IsHermitian) :=
    NormedSpace.exp (t • (gaussianHeisenbergLinearMap h p).toContinuousLinearMap)
  let U := NormedSpace.exp (t • (gaussianHeisenbergLinearMap H p).toContinuousLinearMap)
  let R := physicalEmbedding_hermitian E (isHermitian_spinInteriorHamiltonian (bonds L b) S K g)
  let Uc := NormedSpace.exp (t • (gaussianHeisenbergLinearMap R p).toContinuousLinearMap)
  have hh₁ := (hCut K g hKg L b B S r hr hs E he V hV hf).2 t ht
  have hh₀ := (hCut K g hKg L b B S r hr hs E he 0 Matrix.isHermitian_zero
    (fun _ _ _ _=>Commute.zero_left _)).2 t ht
  have h₁ : ‖F (H.add hV)-Uc‖≤t*(B.card:ℝ)*C*Real.exp (-c*(r:ℝ)) := hh₁
  have h₀ : ‖U-Uc‖≤t*(B.card:ℝ)*C*Real.exp (-c*(r:ℝ)) := by simpa only [add_zero] using hh₀
  have hpair : F (H.add hV)-U=(F (H.add hV)-Uc)-(U-Uc) := by abel
  have htail : Real.exp (-c*(r:ℝ))≤Real.exp (-θ*((r:ℝ)-1)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hθ.le,mul_le_mul_of_nonneg_right hθc (Nat.cast_nonneg r)]
  have hΦ : ‖F (H.add hV)-U‖≤d := by
    rw [hpair]
    have hh := (norm_sub_le ..).trans (add_le_add h₁ h₀)
    apply hh.trans
    change _≤t*(B.card:ℝ)*(2*C)*Real.exp (-θ*((r:ℝ)-1))
    calc _ = t*(B.card:ℝ)*(2*C)*Real.exp (-c*(r:ℝ)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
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
