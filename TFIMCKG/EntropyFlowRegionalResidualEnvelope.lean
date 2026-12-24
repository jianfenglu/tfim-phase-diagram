module
public import TFIMCKG.EntropyFlowPhysicalVectors
public import TFIMCKG.EntropyFlowRotationPathContinuity
public import TFIMCKG.RegionalEntropyPairScales
public import TFIMCKG.ExteriorUnitaryPathEndpoint
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Rank-free operator-norm convergence and the exact physical H/C labels for the
entropy flow. No spectral inverse, Kraus rank, or U-flow assumption is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

section General
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

omit [Nonempty n] in
theorem entropyFlowSourcePartner_eq_halfSech {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (o : Matrix n n ℂ) :
    entropyFlowSourcePartner hQ o=(1/2:ℂ) • modularSechScreen Q o 1 := by
  unfold entropyFlowSourcePartner
  rw [modularSechScreen_eq_bohr hQ,← bohrMultiplier_smul_filter hQ]
  congr 1
  funext ω
  rw [gaussianParentBohrTimeMultiplier_eq,one_mul,mul_inv_rev,div_eq_mul_inv]
  ring

omit [Nonempty n] in
theorem entropyFlowSourcePartner_norm {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (o : Matrix n n ℂ) :
    ‖entropyFlowSourcePartner hQ o‖≤‖o‖/2 := by
  rw [entropyFlowSourcePartner_eq_halfSech hQ,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (modularSechScreen_contract hQ o 1) (by norm_num)).trans_eq
    (by ring)

theorem entropyFlowEuclideanMultiplier_norm (A : Matrix n n ℂ) :
    ‖entropyFlowEuclideanMultiplier A‖≤‖A‖ := by
  rw [entropyFlowEuclideanMultiplier,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  calc
    _ ≤ (1/2:ℝ)*(‖exteriorMultiplier true A‖+‖exteriorMultiplier false A‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1/2:ℝ)*(‖A‖+‖A‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (exterior_multiplier_norm_le true A)
        (exterior_multiplier_norm_le false A)) (by norm_num)
    _ = _ := by ring

theorem entropyFlowEuclideanMultiplier_sub (A B : Matrix n n ℂ) :
    entropyFlowEuclideanMultiplier (A-B)=entropyFlowEuclideanMultiplier A-entropyFlowEuclideanMultiplier B := by
  simp only [entropyFlowEuclideanMultiplier,exterior_multiplier_sub]
  module

/-- The literal heat-and-multiplier commutator is bounded by the *undressed*
centered residual. This uses the physical half-mass of the sech filter. -/
theorem entropyFlowEuclideanStep_norm_le {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (hn : ∀i,‖p i‖≤1)
    (t : ℝ) (ht : 0≤t) (o : Matrix n n ℂ) :
    ‖entropyFlowEuclideanStep hQ p t o‖≤‖o‖ := by
  let P := exteriorDoubledHeatEuclidean hQ p t
  let M := entropyFlowEuclideanMultiplier (entropyFlowSourcePartner hQ o)
  change ‖P*M-M*P‖≤_
  have hP : ‖P‖≤1 := by
    rw [show P=exteriorDoubledHeatEuclidean hQ p t from rfl,exterior_doubled_heat_eq_generator_exp]
    exact exterior_doubled_generator_semigroup_contraction hQ p hp hn t ht
  have hM : ‖M‖≤‖o‖/2 := (entropyFlowEuclideanMultiplier_norm _).trans
    (entropyFlowSourcePartner_norm hQ o)
  calc
    _ ≤ ‖P*M‖+‖M*P‖ := norm_sub_le _ _
    _ ≤ ‖P‖*‖M‖+‖M‖*‖P‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 1*(‖o‖/2)+(‖o‖/2)*1 := by gcongr
    _ = _ := by ring

end General

abbrev EntropyFlowSpinOp (L : ℕ) :=
  ExteriorSpinHilbert (Site L) →L[ℂ] ExteriorSpinHilbert (Site L)

def entropyFlowTFIMResidualOperator (L : ℕ) (b : Boundary) (K g clock : ℝ)
    (x : Site L) (r₀ j : ℕ) (o : SpinCutMatrix (Site L)) : EntropyFlowSpinOp L :=
  let H := hamiltonian_isHermitian L b K g
  let R := regionalExpansionScale r₀
  let B := spinLightConeBall b x (R j)
  let t := Real.exp (clock*(1+(R j:ℝ))^4)
  let Φ k := (regionalResidualChannel b K g clock x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
  entropyFlowEuclideanStep H (exteriorTFIMRegionalProposal L B) t (regionalResidualIterate Φ o j)

set_option maxHeartbeats 900000 in
theorem entropyFlowCenter_mem_ball {L : ℕ} (b : Boundary) (x : Site L) (r₀ : ℕ)
    {Q X : SpinCutMatrix (Site L)} (hQ : Q.IsHermitian)
    (hX : X∈spinCutAlgebra (spinLightConeBall b x r₀:Set _)) :
    entropyFlowCenter hQ X∈spinCutAlgebra (spinLightConeBall b x r₀:Set _) := by
  let A := spinCutAlgebra (spinLightConeBall b x r₀:Set (Site L))
  let c : ℂ := ((gibbsDensity Q hQ).matrix*X).trace.re
  change X-c • (1:SpinCutMatrix (Site L))∈A
  exact A.sub_mem hX (A.smul_mem A.one_mem c)

theorem entropyFlowCenter_norm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q X : Matrix n n ℂ} (hQ : Q.IsHermitian) : ‖entropyFlowCenter hQ X‖≤2*‖X‖ := by
  unfold entropyFlowCenter
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_one,mul_one,two_mul]
  exact add_le_add le_rfl (exterior_gibbs_test_abs_le_norm hQ X)

theorem entropyFlowTFIMResidualOperator_norm (L : ℕ) (b : Boundary) (K g clock : ℝ)
    (x : Site L) (r₀ j : ℕ) (o : SpinCutMatrix (Site L)) :
    let Φ k := (regionalResidualChannel b K g clock x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    ‖entropyFlowTFIMResidualOperator L b K g clock x r₀ j o‖≤‖regionalResidualIterate Φ o j‖ := by
  intro Φ
  unfold entropyFlowTFIMResidualOperator
  exact entropyFlowEuclideanStep_norm_le (hamiltonian_isHermitian L b K g) _
    (fun a=>pauliProposals_isHermitian L _) (fun a=>norm_pauliProposals_spectral_le ..)
    _ (Real.exp_pos _).le _

/-- Same exact H/C list as the checked filtered column-moment theorem.
No abstract or newly chosen Kraus representation enters the trajectory. -/
theorem entropyFlowTFIMResidualOperator_apply_pairs (L : ℕ) (b : Boundary) (K g clock : ℝ)
    (x : Site L) (r₀ j : ℕ) (o Y : SpinCutMatrix (Site L)) :
    let R := regionalExpansionScale r₀
    let B := spinLightConeBall b x (R j)
    let t := Real.exp (clock*(1+(R j:ℝ))^4)
    let Φ k := (regionalResidualChannel b K g clock x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    let O := regionalResidualIterate Φ o j
    let H := tfimRegionalH L b K g B t (Real.exp_pos _).le
    let C := tfimRegionalC L b K g B t (Real.exp_pos _).le O
    entropyFlowTFIMResidualOperator L b K g clock x r₀ j o (gaussianVectorizeEquiv _ Y) =
      gaussianVectorizeEquiv (SpinConfig (Site L))
        (Finset.univ.sum (fun a : (SpinConfig (Site L) × SpinConfig (Site L)) × Bool =>
          (H a*Y*C a-C a*Y*H a : SpinCutMatrix (Site L)))) := by
  intro R B t Φ O H C
  let hQ := hamiltonian_isHermitian L b K g
  let p := exteriorTFIMRegionalProposal L B
  let hp (a : B×Fin 3) := pauliProposals_isHermitian L (a.1.1,a.2)
  change entropyFlowEuclideanStep hQ p t O (gaussianVectorizeEquiv _ Y)=_
  rw [entropyFlowEuclideanStep_apply hQ p hp t (Real.exp_pos _).le O Y,
    entropyFlowRegionalStep_actual_pairs hQ p hp t (Real.exp_pos _).le O Y]
  rfl

/-- Actual absolute convergence in doubled operator norm, conditional only
on the two physical regional estimates that enter the manuscript's telescope. -/
theorem entropyFlowTFIMResidualOperator_summable
    (L : ℕ) (b : Boundary) (K g A c : ℝ) (hc : 0<c) (x : Site L)
    (r₀ : ℕ) (hr : 2≤r₀) (o : SpinCutMatrix (Site L)) (D E : ℝ) (hD : 0≤D) (hE : 0≤E) :
    let R := regionalExpansionScale r₀
    let Φ j := (regionalResidualChannel b K g A x r₀ j : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    (∀ j,‖Φ j o‖≤D*Real.exp (-c*(R j:ℝ))) →
    (∀ j k,k<j → ∀ X, ‖Φ j (Φ k X)-Φ j X‖≤(E*Real.exp (-c*(R j:ℝ)))*‖X‖) →
    Summable (fun j=>‖entropyFlowTFIMResidualOperator L b K g A x r₀ j o‖) := by
  intro R Φ hmix habs
  have h := (tfimRegional_residual_decomposition L b K g A c hc x r₀ hr o D E hD hE hmix habs).2.1
  exact h.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>
    entropyFlowTFIMResidualOperator_norm L b K g A x r₀ j o)

end TFIMCKG
