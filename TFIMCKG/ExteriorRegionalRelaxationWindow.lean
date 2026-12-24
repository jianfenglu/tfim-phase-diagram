module
public import TFIMCKG.ExteriorRegionalIdleWindow
public import TFIMCKG.TiltedEntropyProjection
public import TFIMCKG.FaithfulAbsorptionReduction

/-! Proposition 5.7: late cut expectation and extension to singular
initial states. No gap of a nonprimitive regional chain is requested.
The only use of static phase information is the localized expectation
of the actual minimizing tilt against the ambient Gibbs expectation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n a j : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype a] [DecidableEq a] [Nonempty a] [Fintype j]

theorem exterior_regional_idle_cut_expectation {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian)
    {u t : ℝ} (hu : 0<u) (hut : u<t) (ρ : FaithfulDensityMatrix (n×a))
    (X : Matrix (n×a) (n×a) ℂ) (μ : ℂ) (bias d : ℝ)
    (Ext : Matrix (n×a) (n×a) ℂ→Prop) :
    let J := physicalIdleEmbedding (n:=n) (m:=a)
    let hR := physicalEmbedding_hermitian J hQ
    let q := fun i=>J (p i)
    let E := fun η : FaithfulDensityMatrix (n×a)=>gaussianParentForm (J Q) q (CFC.sqrt η.matrix)
    (∀η : FaithfulDensityMatrix (n×a), (t-u)*E η≤2*Real.log (Fintype.card n:ℝ)+2*‖Q‖ →
      ∃V,∃hV : V.IsHermitian, Ext V ∧
      let γ := gibbsDensity (J Q+V) (hR.add hV)
      let σ := gibbsDensity (J Q) hR
      umegakiEntropy η σ-umegakiEntropy γ σ≤d ∧ ((η.matrix-γ.matrix)*V).trace.re=0) →
    (∀V,∀hV : V.IsHermitian,Ext V →
      let γ := gibbsState (J Q+V) (hR.add hV)
      ‖(X*γ).trace-μ‖≤bias*‖X‖) →
      ‖(X*gaussianStateEvolution hR q t ρ.matrix).trace-μ‖≤
        ((exteriorRegionalIdleClock Q/u)*(t-u)+Real.sqrt (2*d)+bias)*‖X‖ := by
  intro J hR q E hproject hLPPL
  let hq (i : j) := physicalEmbedding_hermitian J (hp i)
  let S := gaussianFaithfulEvolution hR q hq ρ
  have hEP (η : FaithfulDensityMatrix (n×a)) : E η≤gaussianEntropyProduction hR q η :=
    exterior_regional_gaussian_production_ge_parent hR q hq η
  obtain ⟨s,hs,he,ht⟩ := exterior_regional_idle_faithful_window hQ p hp ρ E hu hut hEP
  obtain ⟨V,hV,hExt,hd,hδ⟩ := hproject (S s) he
  let γ := gibbsDensity (J Q+V) (hR.add hV)
  have hγ := matrixTraceNorm_tilt_le_of_freeEnergy (S s) hR hV hd hδ.le
  rw [add_zero] at hγ
  have hnear := (matrixTraceNorm_triangle (S t).matrix (S s).matrix γ.matrix).trans (add_le_add ht hγ)
  have hS : (S t).matrix=gaussianStateEvolution hR q t ρ.matrix := by
    change gaussianStateEvolution hR q (max 0 t) ρ.matrix=_
    rw [max_eq_right (hu.trans hut).le]
  rw [←hS]
  have htrace : (X*(S t).matrix).trace-μ=
      (X*((S t).matrix-γ.matrix)).trace+((X*γ.matrix).trace-μ) := by
    simp only [mul_sub,Matrix.trace_sub]; ring
  rw [htrace]
  have hA : ‖(X*((S t).matrix-γ.matrix)).trace‖ ≤
      ‖X‖*((exteriorRegionalIdleClock Q/u)*(t-u)+Real.sqrt (2*d)) :=
    (norm_trace_mul_le_opNorm_mul_traceNorm X _).trans
      (mul_le_mul_of_nonneg_left hnear (norm_nonneg X))
  exact (norm_add_le _ _).trans ((add_le_add hA (hLPPL V hV hExt)).trans_eq (by ring))

/-- Passing from full rank to all inputs requires no spectral-floor cost.
The comparison expectation need not belong to the cut invariant state. -/
theorem exterior_regional_norm_bound_from_faithful {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Z : Matrix n n ℂ→ₗ[ℂ]V) (σ : FaithfulDensityMatrix n) {b : ℝ}
    (hF : ∀ρ : FaithfulDensityMatrix n,‖Z ρ.matrix‖≤b)
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace=1) :
    ‖Z ρ‖≤b := by
  by_contra! h
  let d := ‖Z ρ‖
  have hb : 0≤b := (norm_nonneg _).trans (hF σ)
  have hd : b<d := h
  have hdp : 0<d := hb.trans_lt hd
  let c := (d-b)/(4*d)
  have hc : 0<c := div_pos (sub_pos.mpr hd) (by positivity)
  have hc₁ : c<1 := by unfold c; rw [div_lt_one (by positivity)];linarith
  have hcE : c*(4*d)=d-b := div_mul_cancel₀ _ (by positivity)
  let γ : FaithfulDensityMatrix n := {
    matrix := c • σ.matrix+(1-c) • ρ
    posDef := (σ.posDef.smul hc).add_posSemidef (hρ.smul (sub_nonneg.mpr hc₁.le))
    trace_one := by rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,σ.trace_one,htr]
                    simp only [←add_smul];simp }
  have hZ : Z γ.matrix=(c:ℂ) • Z σ.matrix+((1-c:ℝ):ℂ) • Z ρ := by
    change Z (c • σ.matrix+(1-c) • ρ)=_
    simp only [map_add,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul] <;> rfl
  have hL : ((1-c:ℝ):ℂ) • Z ρ=Z γ.matrix-(c:ℂ) • Z σ.matrix := by rw [hZ,add_sub_cancel_left]
  have hO := (congrArg norm hL).trans_le (norm_sub_le _ _)
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hc.le,abs_of_nonneg (sub_nonneg.mpr hc₁.le)] at hO
  have hB := hO.trans (add_le_add (hF γ) (mul_le_mul_of_nonneg_left (hF σ) hc.le))
  change (1-c)*d≤b+c*b at hB
  nlinarith only [hB,hcE,mul_le_mul_of_nonneg_left hd.le hc.le,hd]

end TFIMCKG
