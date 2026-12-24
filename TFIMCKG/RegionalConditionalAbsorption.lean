module
public import TFIMCKG.RegionalClockSmoothing
public import TFIMCKG.FaithfulAbsorptionReduction
public import TFIMCKG.TiltedEntropyProjection
public import TFIMCKG.RegionalNestedTiltReturn

/-! Exact late-time closure of Lemma 5.8 from its named static and
entropy-production suppliers. The quantitative time-window, return
norms and order of composition are proved, not hidden in the suppliers. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n ι κ : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι] [Fintype κ]

theorem gaussian_nested_absorption_from_low_energy {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (q : κ→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (hq : ∀i,(q i).IsHermitian)
    {u a b : ℝ} (hu : 0≤u) (ha : 0<a) (hab : a<b)
    (E : FaithfulDensityMatrix n→ℝ) (c : ℝ) (hE : ∀η,c*E η≤gaussianEntropyProduction hQ q η)
    (Ext : Matrix n n ℂ→Prop) {d δ β : ℝ} (hβ : 0≤β)
    (hproject : ∀η : FaithfulDensityMatrix n, (b-a)*(c*E η)≤Real.log (Fintype.card n:ℝ)+2*‖Q‖ →
      ∃V,∃hV : V.IsHermitian, Ext V ∧
      let γ := gibbsDensity (Q+V) (hQ.add hV)
      let σ := gibbsDensity Q hQ
      umegakiEntropy η σ-umegakiEntropy γ σ≤d ∧ ((η.matrix-γ.matrix)*V).trace.re≤δ)
    (hext : ∀V,∀hV : V.IsHermitian,Ext V →
      let γ := gibbsState (Q+V) (hQ.add hV)
      matrixTraceNorm (gaussianStateEvolution hQ p u γ-γ)≤β) :
    let Φ := gaussianRegionalSemigroupCP hQ p hp u hu
    let Ψ := gaussianRegionalSemigroupCP hQ q hq b (ha.trans hab).le
    let ε := 2*((gaussianClockConstant Q/a)*(b-a)+Real.sqrt (2*(d+δ)))+β
    (∀X : Matrix n n ℂ,X.IsHermitian → ‖Ψ (Φ X)-Ψ X‖≤ε*‖X‖) ∧
      ∀X : Matrix n n ℂ, ‖Ψ (Φ X)-Ψ X‖≤2*ε*‖X‖ := by
  intro Φ Ψ ε
  have hc := (mul_nonneg ha.le (norm_nonneg _)).trans (gaussianHeisenberg_smoothing hQ q hq ha)
  have hε : 0≤ε := by dsimp only [ε];positivity [sub_nonneg.mpr hab.le]
  apply gaussian_nested_absorption_of_faithful_return hQ p q hp hq hu (ha.trans hab).le hε
  intro ρ
  let S := gaussianFaithfulEvolution hQ q hq ρ
  obtain ⟨s,hs,he,ht⟩ := gaussianFaithfulEvolution_window_bridge hQ q hq ρ E c hE ha hab
  obtain ⟨V,hV,hExt,hd,hδ⟩ := hproject (S s) he
  let γ := gibbsDensity (Q+V) (hQ.add hV)
  have hγ := matrixTraceNorm_tilt_le_of_freeEnergy (S s) hQ hV hd hδ
  have hnear := (matrixTraceNorm_triangle (S b).matrix (S s).matrix γ.matrix).trans (add_le_add ht hγ)
  have hreturn := gaussianStateEvolution_return_nearby hQ p hp u hu (S b).matrix γ.matrix
  have hh := hreturn.trans (add_le_add (mul_le_mul_of_nonneg_left hnear (by norm_num : (0:ℝ)≤2)) (hext V hV hExt))
  change matrixTraceNorm (gaussianStateEvolution hQ p u (gaussianStateEvolution hQ q b ρ.matrix)-
    gaussianStateEvolution hQ q b ρ.matrix)≤ε
  change matrixTraceNorm (gaussianStateEvolution hQ p u (gaussianStateEvolution hQ q (max 0 b) ρ.matrix)-
    gaussianStateEvolution hQ q (max 0 b) ρ.matrix)≤ε at hh
  rwa [max_eq_right (ha.trans hab).le] at hh

end TFIMCKG
