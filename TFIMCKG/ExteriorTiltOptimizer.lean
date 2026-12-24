module
public import TFIMCKG.ExteriorTiltCoercivity

/-! Exact information projection on a finite quantum exterior. Minimizing the
dual objective over traceless Hermitian exterior fields gives a Gibbs state
which matches every exterior moment. The first-variation argument uses
Klein's inequality and continuity only. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Topology Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
private theorem etWeightContinuous {P : Type*} [TopologicalSpace P] {Q : P→Matrix n n ℂ} (h : Continuous Q) :
    Continuous (fun t=>gibbsWeight (Q t)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  exact (NormedSpace.exp_continuous : Continuous (NormedSpace.exp : Matrix n n ℂ→_)).comp h.neg

omit [Nonempty n] in
private theorem etPartitionContinuous {P : Type*} [TopologicalSpace P] {Q : P→Matrix n n ℂ} (h : Continuous Q) :
    Continuous (fun t=>partitionFunction (Q t)) :=
  Complex.continuous_re.comp (etWeightContinuous h).matrix_trace

private theorem etStateContinuous {P : Type*} [TopologicalSpace P] {Q : P→Matrix n n ℂ} (h : Continuous Q)
    (hQ : ∀t,(Q t).IsHermitian) : Continuous (fun t=>gibbsState (Q t) (hQ t)) :=
  ((etPartitionContinuous h).inv₀ (fun t=>(partitionFunction_pos _ (hQ t)).ne')).smul (etWeightContinuous h)

theorem exteriorTiltObjective_has_min (ρ : FaithfulDensityMatrix n) {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Submodule ℝ (Matrix n n ℂ)) (hS : ∀V∈S,V.IsHermitian ∧ V.trace=0) :
    ∃V : S,∀F : S,exteriorTiltObjective ρ Q V≤exteriorTiltObjective ρ Q F := by
  have hh : Continuous (fun V:S=>Q+(V:Matrix n n ℂ)) := continuous_const.add continuous_subtype_val
  have hobj : Continuous (fun V:S=>exteriorTiltObjective ρ Q V) :=
    ((etPartitionContinuous hh).log fun V=>(partitionFunction_pos _ (hQ.add (hS V V.2).1)).ne').add
      (Complex.continuous_re.comp (continuous_const.mul continuous_subtype_val).matrix_trace)
  apply hobj.exists_forall_le' 0
  obtain ⟨δ,hδ,h⟩ := exteriorTiltObjective_coercive ρ hQ
  let C := Real.log (Fintype.card n:ℝ)+2*‖Q‖
  have hh₀ := (tendsto_atTop.mp (tendsto_norm_cocompact_atTop (E:=S))) (1+C/δ)
  filter_upwards [hh₀] with W hW
  have he := h W (hS W W.2).1 (hS W W.2).2
  change 1+C/δ≤‖(W:Matrix n n ℂ)‖ at hW
  have hC : C≤δ*(‖(W:Matrix n n ℂ)‖-1) := (div_le_iff₀' hδ).mp (by linarith only [hW])
  change exteriorTiltObjective ρ Q 0≤_
  simp only [exteriorTiltObjective,add_zero,mul_zero,Matrix.trace_zero,Complex.zero_re]
  change Real.log (partitionFunction Q)≤exteriorTiltObjective ρ Q W
  change Real.log (partitionFunction Q)-C+δ*(_-1)≤_ at he
  linarith only [he,hC]

private theorem etLogIncrement {H D : Matrix n n ℂ} (hH : H.IsHermitian) (hD : D.IsHermitian) :
    Real.log (partitionFunction (H+D))-Real.log (partitionFunction H)≤
      -((gibbsState (H+D) (hH.add hD))*D).trace.re := by
  let γ := gibbsDensity (H+D) (hH.add hD)
  have h := umegakiEntropy_nonneg γ (gibbsDensity H hH)
  have he := umegakiEntropy_gibbsDensity γ (H+D) (hH.add hD)
  change umegakiEntropy γ γ=_ at he
  rw [umegakiEntropy_self] at he
  rw [umegakiEntropy_gibbsDensity] at h
  simp only [mul_add,Matrix.trace_add,Complex.add_re] at he
  change _≤-(γ.matrix*D).trace.re
  linarith only [he,h]

private theorem etStationaryLe (ρ : FaithfulDensityMatrix n) {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Submodule ℝ (Matrix n n ℂ)) (hS : ∀V∈S,V.IsHermitian) (V A : S)
    (hm : ∀F:S,exteriorTiltObjective ρ Q V≤exteriorTiltObjective ρ Q F) :
    let γ := gibbsState (Q+(V:Matrix n n ℂ)) (hQ.add (hS V V.2))
    (γ*(A:Matrix n n ℂ)).trace.re≤(ρ.matrix*(A:Matrix n n ℂ)).trace.re := by
  intro γ
  let H := Q+(V:Matrix n n ℂ)
  have hH : H.IsHermitian := hQ.add (hS V V.2)
  let D (t:ℝ) := t • (A:Matrix n n ℂ)
  have hd (t:ℝ) : (D t).IsHermitian := (hS A A.2).smul (by simp [IsSelfAdjoint])
  let G (t:ℝ) := gibbsState (H+D t) (hH.add (hd t))
  have hc : Continuous G := etStateContinuous (continuous_const.add (continuous_id.smul continuous_const)) _
  let f (t:ℝ) := (G t*(A:Matrix n n ℂ)).trace.re
  have hcf : Continuous f := Complex.continuous_re.comp (hc.mul continuous_const).matrix_trace
  have hf : ∀t:ℝ,0<t → f t≤(ρ.matrix*(A:Matrix n n ℂ)).trace.re := by
    intro t ht
    have h := hm (V+t • A)
    have he := etLogIncrement hH (hd t)
    change _≤-((G t)*(t • (A:Matrix n n ℂ))).trace.re at he
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul] at he
    change Real.log (partitionFunction H)+(ρ.matrix*(V:Matrix n n ℂ)).trace.re≤
      Real.log (partitionFunction (Q+((V:Matrix n n ℂ)+D t)))+(ρ.matrix*((V:Matrix n n ℂ)+D t)).trace.re at h
    rw [←add_assoc,mul_add,Matrix.trace_add,Complex.add_re] at h
    change _≤ Real.log (partitionFunction (H+D t))+((ρ.matrix*(V:Matrix n n ℂ)).trace.re+
      (ρ.matrix*(t • (A:Matrix n n ℂ))).trace.re) at h
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul] at h
    apply (mul_le_mul_iff_right₀ ht).mp
    dsimp only [f];linarith only [he,h]
  have h0 : G 0=γ := by
    have aux (X Y : Matrix n n ℂ) (hx : X.IsHermitian) (hy : Y.IsHermitian) (e : X=Y) : gibbsState X hx=gibbsState Y hy := by subst Y;rfl
    exact aux _ _ _ _ (show H+D 0=H by dsimp only [D];rw [zero_smul,add_zero])
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hcf.continuousAt.continuousWithinAt
  have hh : f 0≤(ρ.matrix*(A:Matrix n n ℂ)).trace.re :=
    le_of_tendsto hlim (Filter.mem_of_superset self_mem_nhdsWithin (fun t ht=>hf t ht))
  simpa only [f,h0] using hh

theorem exteriorTilt_exists_match (ρ : FaithfulDensityMatrix n) {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Submodule ℝ (Matrix n n ℂ)) (hS : ∀V∈S,V.IsHermitian ∧ V.trace=0) :
    ∃V : S, let γ := gibbsDensity (Q+(V:Matrix n n ℂ)) (hQ.add (hS V V.2).1)
      ∀A:S,((ρ.matrix-γ.matrix)*(A:Matrix n n ℂ)).trace.re=0 := by
  obtain ⟨V,hm⟩ := exteriorTiltObjective_has_min ρ hQ S hS
  refine ⟨V,?_⟩
  intro γ A
  have h1 := etStationaryLe ρ hQ S (fun F hF=>(hS F hF).1) V A hm
  have h2 := etStationaryLe ρ hQ S (fun F hF=>(hS F hF).1) V (-A) hm
  change (γ.matrix*(A:Matrix n n ℂ)).trace.re≤_ at h1
  change (γ.matrix*(-(A:Matrix n n ℂ))).trace.re≤(ρ.matrix*(-(A:Matrix n n ℂ))).trace.re at h2
  simp only [mul_neg,Matrix.trace_neg,Complex.neg_re] at h2
  rw [sub_mul,Matrix.trace_sub,Complex.sub_re]
  linarith
end TFIMCKG
