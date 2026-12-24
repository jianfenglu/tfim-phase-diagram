module
public import TFIMCKG.ExteriorRegionalIdleWindow
public import TFIMCKG.RegionalConditionalAbsorption

/-! The exact late-window triangle for the nested absorption estimate.
The bound is uniform in the finite idle register. The geometric input
to this theorem is the selected cut projection and tilted early return. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n a j k : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype a] [DecidableEq a] [Nonempty a] [Fintype j] [Fintype k]

theorem exterior_regional_idle_absorption {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (q : k→Matrix n n ℂ)
    (hp : ∀i,(p i).IsHermitian) (hq : ∀i,(q i).IsHermitian)
    {u l t : ℝ} (hu : 0≤u) (hl : 0<l) (hlt : l<t)
    (E : FaithfulDensityMatrix (n×a)→ℝ) (Ext : Matrix (n×a) (n×a) ℂ→Prop)
    (d β : ℝ) (hβ : 0≤β) :
    let J := physicalIdleEmbedding (n:=n) (m:=a)
    let hR := physicalEmbedding_hermitian J hQ
    let P := fun i=>J (p i)
    let R := fun i=>J (q i)
    let hP := fun i=>physicalEmbedding_hermitian J (hp i)
    let hR' := fun i=>physicalEmbedding_hermitian J (hq i)
    (∀η,E η≤gaussianEntropyProduction hR R η) →
    (∀η : FaithfulDensityMatrix (n×a), (t-l)*E η≤2*Real.log (Fintype.card n:ℝ)+2*‖Q‖ →
      ∃V,∃hV : V.IsHermitian, Ext V ∧
      let γ := gibbsDensity (J Q+V) (hR.add hV)
      let σ := gibbsDensity (J Q) hR
      umegakiEntropy η σ-umegakiEntropy γ σ≤d ∧ ((η.matrix-γ.matrix)*V).trace.re=0) →
    (∀V,∀hV : V.IsHermitian,Ext V →
      let γ := gibbsState (J Q+V) (hR.add hV)
      matrixTraceNorm (gaussianStateEvolution hR P u γ-γ)≤β) →
    let Φ := gaussianRegionalSemigroupCP hR P hP u hu
    let Ψ := gaussianRegionalSemigroupCP hR R hR' t (hl.trans hlt).le
    let ε := 2*((exteriorRegionalIdleClock Q/l)*(t-l)+Real.sqrt (2*d))+β
    (∀X : Matrix (n×a) (n×a) ℂ,X.IsHermitian → ‖Ψ (Φ X)-Ψ X‖≤ε*‖X‖) ∧
      ∀X : Matrix (n×a) (n×a) ℂ,‖Ψ (Φ X)-Ψ X‖≤2*ε*‖X‖ := by
  intro J hR P R hP hR' hE hproject hext Φ Ψ ε
  have hcard : 1≤(Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty n)
  have hlog := Real.log_nonneg hcard
  have hclock : 0≤exteriorRegionalIdleClock Q := by unfold exteriorRegionalIdleClock; positivity
  have hε : 0≤ε := by dsimp only [ε];positivity [sub_nonneg.mpr hlt.le]
  apply gaussian_nested_absorption_of_faithful_return hR P R hP hR' hu (hl.trans hlt).le hε
  intro ρ
  let S := gaussianFaithfulEvolution hR R hR' ρ
  obtain ⟨s,hs,he,ht⟩ := exterior_regional_idle_faithful_window hQ q hq ρ E hl hlt hE
  obtain ⟨V,hV,hExt,hd,hδ⟩ := hproject (S s) he
  let γ := gibbsDensity (J Q+V) (hR.add hV)
  have hγ := matrixTraceNorm_tilt_le_of_freeEnergy (S s) hR hV hd hδ.le
  rw [add_zero] at hγ
  have hnear := (matrixTraceNorm_triangle (S t).matrix (S s).matrix γ.matrix).trans (add_le_add ht hγ)
  have hreturn := gaussianStateEvolution_return_nearby hR P hP u hu (S t).matrix γ.matrix
  have hh := hreturn.trans (add_le_add (mul_le_mul_of_nonneg_left hnear (by norm_num : (0:ℝ)≤2)) (hext V hV hExt))
  change matrixTraceNorm (gaussianStateEvolution hR P u (gaussianStateEvolution hR R (max 0 t) ρ.matrix)-
    gaussianStateEvolution hR R (max 0 t) ρ.matrix)≤ε at hh
  rwa [max_eq_right (hl.trans hlt).le] at hh

end TFIMCKG
