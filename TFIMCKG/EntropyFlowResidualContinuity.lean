module
public import TFIMCKG.EntropyFlowResidualFifthShell
public import TFIMCKG.ExteriorPathFilterContinuity
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Finite-volume continuity for the literal residual recursion and the
doubled V commutator. No spectral eigenbasis selection, no re-centering
relative to the cut reference, and no uniform inverse Gibbs norm. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

omit [Nonempty n] in
theorem entropyFlowPartition_continuous_on {I : Type*} [TopologicalSpace I] {s : Set I}
    (Q : I→Matrix n n ℂ) (h : ContinuousOn Q s) :
    ContinuousOn (fun t=>partitionFunction (Q t)) s := by
  unfold partitionFunction gibbsWeight
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  exact Complex.continuous_re.comp_continuousOn
    ((Matrix.traceLinearMap (n:=n) (R:=ℂ) (α:=ℂ)).toContinuousLinearMap.continuous.comp_continuousOn
      (NormedSpace.exp_continuous.comp_continuousOn h.neg))

def entropyFlowFourthInverse (Q : Matrix n n ℂ) : Matrix n n ℂ :=
  Real.sqrt (Real.sqrt (partitionFunction Q)) • NormedSpace.exp ((1/4:ℝ) • Q)

theorem entropyFlowFourthInverse_eq_unit_inv (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    entropyFlowFourthInverse Q = (↑((entropyGibbsFourthUnit Q hQ)⁻¹):Matrix n n ℂ) := by
  let R := entropyGibbsFourthUnit Q hQ
  have he : entropyFlowFourthInverse Q*(R : Matrix n n ℂ)=1 := by
    rw [entropyGibbsFourthUnit_val]
    unfold entropyFlowFourthInverse gibbsFourthRoot gibbsWeight
    rw [smul_mul_smul_comm,mul_inv_cancel₀
      ((Real.sqrt_pos.2 (Real.sqrt_pos.2 (partitionFunction_pos Q hQ))).ne'),one_smul]
    let Z : Matrix n n ℂ := (1/4:ℝ) • Q
    change NormedSpace.exp Z*NormedSpace.exp (-Z)=1
    rw [←Matrix.exp_add_of_commute Z (-Z) (Commute.refl Z).neg_right,add_neg_cancel,NormedSpace.exp_zero]
  have hr : (R:Matrix n n ℂ)*(↑R⁻¹:Matrix n n ℂ)=1 := R.val_inv
  change entropyFlowFourthInverse Q=(↑R⁻¹:Matrix n n ℂ)
  calc
    _ = entropyFlowFourthInverse Q*((R:Matrix n n ℂ)*(↑R⁻¹:Matrix n n ℂ)) := by rw [hr,mul_one]
    _ = _ := by rw [←mul_assoc,he,one_mul]

theorem entropyFlowFourthRoots_continuous_on {I : Type*} [TopologicalSpace I] {s : Set I}
    (Q : I→Matrix n n ℂ) (hQ : ∀t,(Q t).IsHermitian) (h : ContinuousOn Q s) :
    ContinuousOn (fun t=>gibbsFourthRoot (Q t) (hQ t)) s ∧
    ContinuousOn (fun t=>entropyFlowFourthInverse (Q t)) s := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hZ := Real.continuous_sqrt.comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn (entropyFlowPartition_continuous_on Q h))
  have hz (u : I) : Real.sqrt (Real.sqrt (partitionFunction (Q u)))≠0 :=
    (Real.sqrt_pos.2 (Real.sqrt_pos.2 (partitionFunction_pos (Q u) (hQ u)))).ne'
  constructor
  · unfold gibbsFourthRoot gibbsWeight
    exact (hZ.inv₀ fun u _=>hz u).smul
      (NormedSpace.exp_continuous.comp_continuousOn (h.const_smul (1/4:ℝ)).neg)
  · unfold entropyFlowFourthInverse
    exact hZ.smul (NormedSpace.exp_continuous.comp_continuousOn (h.const_smul (1/4:ℝ)))

/-- Exact physical channel evaluation as the inverse Gibbs sandwich of the
doubled heat action; the inverse is a continuous finite-volume function. -/
theorem entropyFlowRegionalChannel_doubled_formula {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀ a,(p a).IsHermitian) (t : ℝ) (ht : 0≤t)
    (X : Matrix n n ℂ) :
    let R := gibbsFourthRoot Q hQ
    let W := entropyFlowFourthInverse Q
    let v := gaussianVectorizeEquiv n
    let P := exteriorDoubledHeatEuclidean hQ p t
    gaussianRegionalSemigroupCP hQ p hp t ht X =
      W*(v.symm (P (v (R*X*R))))*W := by
  intro R W v P
  have hh : P (v (R*X*R)) = v (R*(gaussianRegionalSemigroupCP hQ p hp t ht X)*R) := by
    unfold P
    rw [exteriorDoubledHeatEuclidean_apply,←entropyFlowPhysicalHeat_eq_doubled hQ p hp t ht,
      entropyFlowPhysicalHeat_on_sandwich]
    rfl
  rw [hh,v.symm_apply_apply]
  let U := entropyGibbsFourthUnit Q hQ
  have hU : (U:Matrix n n ℂ)=R := entropyGibbsFourthUnit_val Q hQ
  have hW : W=(↑U⁻¹:Matrix n n ℂ) := entropyFlowFourthInverse_eq_unit_inv Q hQ
  have h₁ : R*W=1 := by
    rw [←hU,hW]
    exact U.val_inv
  have h₂ : W*R=1 := by
    rw [←hU,hW]
    exact U.inv_val
  symm
  calc
    _ = (W*R)*(gaussianRegionalSemigroupCP hQ p hp t ht X)*(R*W) := by simp only [mul_assoc]
    _ = _ := by rw [h₂,h₁,one_mul,mul_one]

theorem entropyFlowRegionalChannel_eval_continuous_on {I : Type*} [PseudoMetricSpace I]
    {s : Set I} (Q X : I→Matrix n n ℂ) (hQ : ∀u,(Q u).IsHermitian)
    (hQc : ContinuousOn Q s) (hXc : ContinuousOn X s) (p : j→Matrix n n ℂ)
    (hp : ∀a,(p a).IsHermitian) (hn : ∀a,‖p a‖≤1) (t : ℝ) (ht : 0≤t) :
    ContinuousOn (fun u=>gaussianRegionalSemigroupCP (hQ u) p hp t ht (X u)) s := by
  let R u := gibbsFourthRoot (Q u) (hQ u)
  let W u := entropyFlowFourthInverse (Q u)
  let v := (gaussianVectorizeEquiv n).toContinuousLinearEquiv
  let P u := exteriorDoubledHeatEuclidean (hQ u) p t
  have hP : ContinuousOn P s := exterior_heat_continuous_on Q hQ hQc p hp hn t ht
  obtain ⟨hR,hW⟩ := entropyFlowFourthRoots_continuous_on Q hQ hQc
  have hZ : ContinuousOn (fun u=>v.symm (P u (v (R u*X u*R u)))) s :=
    v.symm.continuous.comp_continuousOn (hP.clm_apply
      (v.continuous.comp_continuousOn ((hR.mul hXc).mul hR)))
  apply ((hW.mul hZ).mul hW).congr
  intro u _
  exact entropyFlowRegionalChannel_doubled_formula (hQ u) p hp t ht (X u)

theorem entropyFlowCenter_continuous_on {I : Type*} [TopologicalSpace I] {s : Set I}
    (Q X : I→Matrix n n ℂ) (hQ : ∀u,(Q u).IsHermitian)
    (hQc : ContinuousOn Q s) (hXc : ContinuousOn X s) :
    ContinuousOn (fun u=>entropyFlowCenter (hQ u) (X u)) s := by
  let c u := ((gibbsDensity (Q u) (hQ u)).matrix*X u).trace.re
  have hc : ContinuousOn c s := by
    change ContinuousOn (fun u=>(gibbsState (Q u) (hQ u)*X u).trace.re) s
    exact Complex.continuous_re.comp_continuousOn
      ((Matrix.traceLinearMap (n:=n) (R:=ℂ) (α:=ℂ)).toContinuousLinearMap.continuous.comp_continuousOn
        ((exterior_gibbs_state_continuous_on Q hQ hQc).mul hXc))
  exact hXc.sub ((Complex.continuous_ofReal.comp_continuousOn hc).smul continuousOn_const)

theorem entropyFlowTFIMResidualIterate_continuous_on {I : Type*} [PseudoMetricSpace I] {s : Set I}
    (L : ℕ) (b : Boundary) (K g : I→ℝ) (A : ℝ) (x : Site L) (r₀ j : ℕ)
    (o : I→SpinCutMatrix (Site L)) (ho : ContinuousOn o s) (hK : ContinuousOn K s) (hg : ContinuousOn g s) :
    ContinuousOn (fun u=>regionalResidualIterate
      (fun k=>(regionalResidualChannel b (K u) (g u) A x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L)))
      (o u) j) s := by
  let Q u := hamiltonian L b (K u) (g u)
  let hQ u := hamiltonian_isHermitian L b (K u) (g u)
  have hQc : ContinuousOn Q s := by
    unfold Q hamiltonian
    fun_prop
  induction j with
  | zero => exact ho
  | succ j ih =>
    let r := regionalExpansionScale r₀ j
    let B := spinLightConeBall b x r
    let p := exteriorTFIMRegionalProposal L B
    let t := Real.exp (A*(1+(r:ℝ))^4)
    let X u := regionalResidualIterate
      (fun k=>(regionalResidualChannel b (K u) (g u) A x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))) (o u) j
    exact entropyFlowRegionalChannel_eval_continuous_on Q X hQ hQc ih p
      (fun a=>pauliProposals_isHermitian L _) (fun a=>norm_pauliProposals_spectral_le ..)
      t (Real.exp_pos _).le

omit [Nonempty n] in
theorem entropyFlowSourcePartner_continuous_on {I : Type*} [PseudoMetricSpace I]
    {s : Set I} (Q X : I→Matrix n n ℂ) (hQ : ∀u,(Q u).IsHermitian)
    (hQc : ContinuousOn Q s) (hXc : ContinuousOn X s) :
    ContinuousOn (fun u=>entropyFlowSourcePartner (hQ u) (X u)) s := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let b := (2*‖X t‖+1)*sechExpMoment 1
  have hL : Filter.Tendsto (fun z : ℝ => b*Real.exp (-z)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul b
  obtain ⟨z,hz⟩ := ((tendsto_order.mp hL).2 ε hε).exists
  have hδ := Real.exp_pos (-z)
  obtain ⟨δ,hδ',hNearQ⟩ := Metric.continuousWithinAt_iff.mp (hQc t ht) _ hδ
  obtain ⟨γ,hγ',hNearX⟩ := Metric.continuousWithinAt_iff.mp (hXc t ht) _ hδ
  refine ⟨min δ γ,lt_min hδ' hγ',fun u hu hdist=>?_⟩
  have hq := hNearQ hu (hdist.trans_le (min_le_left ..))
  have hx := hNearX hu (hdist.trans_le (min_le_right ..))
  rw [dist_eq_norm,norm_sub_rev] at hq hx ⊢
  have he := entropyFlowSourcePartner_cut_of_history (hQ t) (hQ u) (X t) (X u)
    (b:=(2*‖X t‖+1)*Real.exp (-z)) (κ:=1) (by linarith only [Real.pi_gt_three])
    (fun v=>by simpa only [one_mul,Real.exp_add,mul_assoc] using
      exterior_heisenberg_diff_data (hQ t) (hQ u) (X t) (X u) z hq.le hx.le v)
  apply he.trans_lt
  convert hz using 1
  dsimp only [b]
  ring

theorem entropyFlowEuclideanMultiplier_continuous :
    Continuous (entropyFlowEuclideanMultiplier (n:=n)) := by
  unfold entropyFlowEuclideanMultiplier
  exact ((exterior_multiplier_continuous (n:=n) true).add (exterior_multiplier_continuous (n:=n) false)).const_smul (1/2:ℂ)

theorem entropyFlowTFIMResidualOperator_continuous_on {I : Type*} [PseudoMetricSpace I] {s : Set I}
    (L : ℕ) (b : Boundary) (K g : I→ℝ) (A : ℝ) (x : Site L) (r₀ j : ℕ)
    (o : I→SpinCutMatrix (Site L)) (ho : ContinuousOn o s) (hK : ContinuousOn K s) (hg : ContinuousOn g s) :
    ContinuousOn (fun u=>entropyFlowTFIMResidualOperator L b (K u) (g u) A x r₀ j (o u)) s := by
  let Q u := hamiltonian L b (K u) (g u)
  let hQ u := hamiltonian_isHermitian L b (K u) (g u)
  have hQc : ContinuousOn Q s := by
    unfold Q hamiltonian
    fun_prop
  let r := regionalExpansionScale r₀ j
  let B := spinLightConeBall b x r
  let p := exteriorTFIMRegionalProposal L B
  let t := Real.exp (A*(1+(r:ℝ))^4)
  let P u := exteriorDoubledHeatEuclidean (hQ u) p t
  let O u := regionalResidualIterate
    (fun k=>(regionalResidualChannel b (K u) (g u) A x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))) (o u) j
  let m u := entropyFlowSourcePartner (hQ u) (O u)
  have hPc : ContinuousOn P s :=
    exterior_heat_continuous_on Q hQ hQc p (fun a=>pauliProposals_isHermitian L _)
      (fun a=>norm_pauliProposals_spectral_le ..) t (Real.exp_pos _).le
  have hOc : ContinuousOn O s := entropyFlowTFIMResidualIterate_continuous_on L b K g A x r₀ j o ho hK hg
  have hm : ContinuousOn (fun u=>entropyFlowEuclideanMultiplier (m u)) s :=
    entropyFlowEuclideanMultiplier_continuous.comp_continuousOn
      (entropyFlowSourcePartner_continuous_on Q O hQ hQc hOc)
  exact (hPc.mul hm).sub (hm.mul hPc)

/-- Actual V series with the same uniform relaxation and absorption inputs
as its physical telescope. The two constants are unchanged along the path. -/
theorem entropyFlowTFIMResidualSeries_continuous_on {I : Type*} [PseudoMetricSpace I] {s : Set I}
    (L : ℕ) (b : Boundary) (K g : I→ℝ) (A c : ℝ) (hc : 0<c) (x : Site L)
    (r₀ : ℕ) (hr : 2≤r₀) (o : I→SpinCutMatrix (Site L))
    (ho : ContinuousOn o s) (hK : ContinuousOn K s) (hg : ContinuousOn g s)
    (D E M : ℝ) (hD : 0≤D) (hE : 0≤E) (hM : 0≤M) (hMn : ∀u∈s, ‖o u‖≤M)
    (hMix : ∀u∈s, ∀ j,‖regionalResidualChannel b (K u) (g u) A x r₀ j (o u)‖≤
      D*Real.exp (-c*(regionalExpansionScale r₀ j:ℝ)))
    (hAbs : ∀u∈s, ∀ j k,k<j → ∀ X,‖regionalResidualChannel b (K u) (g u) A x r₀ j
      (regionalResidualChannel b (K u) (g u) A x r₀ k X) -
        regionalResidualChannel b (K u) (g u) A x r₀ j X‖≤
        (E*Real.exp (-c*(regionalExpansionScale r₀ j:ℝ)))*‖X‖) :
    ContinuousOn (fun u=>∑'j,entropyFlowTFIMResidualOperator L b (K u) (g u) A x r₀ j (o u)) s := by
  let R := regionalExpansionScale r₀
  let B : ℕ→ℝ
    | 0=>M
    | j+1=>(D+(j:ℝ)*E*M)*Real.exp (-c*(R j:ℝ))
  have hB : Summable B := by
    apply (summable_nat_add_iff 1).mp
    have f₀ := (Real.summable_pow_mul_exp_neg_nat_mul 0 hc).mul_left D
    have f₁ := (Real.summable_pow_mul_exp_neg_nat_mul 1 hc).mul_left (E*M)
    refine (f₀.add f₁).of_nonneg_of_le (fun j=>by change 0≤(D+(j:ℝ)*E*M)*Real.exp (-c*(R j:ℝ)); positivity) ?_
    intro j
    have hRj : (j:ℝ)≤(R j:ℝ) := by
      have h := regionalExpansionScale_lower r₀ hr j
      exact_mod_cast (show j≤R j by dsimp [R]; omega)
    calc
      _ ≤ (D+(j:ℝ)*E*M)*Real.exp (-c*(j:ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hRj (neg_nonpos.mpr hc.le))) (by positivity)
      _ = _ := by simp only [pow_zero,pow_one,one_mul]; ring
  apply continuousOn_tsum (u:=B)
  · exact fun j=>entropyFlowTFIMResidualOperator_continuous_on L b K g A x r₀ j o ho hK hg
  · exact hB
  · intro j u hu
    apply (entropyFlowTFIMResidualOperator_norm L b (K u) (g u) A x r₀ j (o u)).trans
    rcases j with _ | j
    · exact hMn u hu
    · have h := (tfimRegional_residual_decomposition L b (K u) (g u) A c hc x r₀ hr
        (o u) D E hD hE (hMix u hu) (hAbs u hu)).1 j
      apply h.trans
      change (D+(j:ℝ)*E*‖o u‖)*Real.exp (-c*(R j:ℝ))≤(D+(j:ℝ)*E*M)*Real.exp (-c*(R j:ℝ))
      gcongr
      exact hMn u hu

end TFIMCKG
