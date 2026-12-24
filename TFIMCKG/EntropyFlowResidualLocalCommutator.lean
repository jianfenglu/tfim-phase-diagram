module
public import TFIMCKG.EntropyFlowRegionalResidualEnvelope

/-! The actual entropy-generator commutator inherits a common *physical*
collar from its two factors. This estimate is independent of the Kraus index. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

section Generic
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def entropyFlowFactorCommutator (P : EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n))
    (m : Matrix n n ℂ) :=
  P*entropyFlowEuclideanMultiplier m-entropyFlowEuclideanMultiplier m*P

theorem entropyFlowFactorCommutator_diff (P R :
      EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n)) (m q : Matrix n n ℂ) (hP : ‖P‖≤1) :
    ‖entropyFlowFactorCommutator P m-entropyFlowFactorCommutator R q‖≤
      2*‖m-q‖+2*‖q‖*‖P-R‖ := by
  let M := entropyFlowEuclideanMultiplier (n:=n)
  have he : entropyFlowFactorCommutator P m-entropyFlowFactorCommutator R q=
      (P*M (m-q)-M (m-q)*P)+((P-R)*M q-M q*(P-R)) := by
    unfold entropyFlowFactorCommutator
    dsimp only [M]
    rw [entropyFlowEuclideanMultiplier_sub]
    simp only [mul_sub,sub_mul]
    abel
  have hg (S : EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n)) (w : Matrix n n ℂ) :
      ‖S*M w-M w*S‖≤2*‖w‖*‖S‖ := by
    calc
      _ ≤ ‖S*M w‖+‖M w*S‖ := norm_sub_le _ _
      _ ≤ ‖S‖*‖M w‖+‖M w‖*‖S‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
      _ ≤ ‖S‖*‖w‖+‖w‖*‖S‖ := add_le_add
        (mul_le_mul_of_nonneg_left (entropyFlowEuclideanMultiplier_norm w) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (entropyFlowEuclideanMultiplier_norm w) (norm_nonneg _))
      _ = _ := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hh := mul_le_mul_of_nonneg_left hP (by positivity : 0≤2*‖m-q‖)
  exact (add_le_add ((hg P (m-q)).trans hh) (hg (P-R) q)).trans_eq (by ring)

end Generic

theorem entropyFlowFactorCommutator_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set ι} {P : ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι}
    {m : SpinCutMatrix ι} (hP : exteriorDoubledLocalCLM S P) (hm : m∈spinCutAlgebra S) :
    exteriorDoubledLocalCLM S (entropyFlowFactorCommutator P m) := by
  have hM : exteriorDoubledLocalCLM S (entropyFlowEuclideanMultiplier m) := by
    unfold entropyFlowEuclideanMultiplier
    exact exterior_doubled_local_clm_smul
      (exterior_doubled_local_clm_add (exterior_multiplier_exact_paired_support hm true)
        (exterior_multiplier_exact_paired_support hm false)) _
  exact exterior_doubled_local_clm_sub (exterior_doubled_local_clm_mul hP hM)
    (exterior_doubled_local_clm_mul hM hP)

/-- The rank-free local cutting estimate for the literal TFIM entropy term.
The supplied source error is for the exact centered *residual* filter,
not the original source and not an unrelated change of Kraus list. -/
theorem entropyFlowTFIMResidualOperator_common_collar
    (L : ℕ) (b : Boundary) (K g A : ℝ) (x : Site L) (r₀ j ℓ : ℕ)
    (hR : regionalExpansionScale r₀ j≤ℓ)
    (o m : SpinCutMatrix (Site L)) (hm : m∈spinCutAlgebra (spinLightConeBall b x ℓ:Set _))
    (ε δ : ℝ) :
    let R := regionalExpansionScale r₀
    let B := spinLightConeBall b x (R j)
    let S := spinLightConeBall b x ℓ
    let _Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    let _Qc := spinInteriorHamiltonian (bonds L b) S K g
    let hQc := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
    let Φ k := (regionalResidualChannel b K g A x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    let O := regionalResidualIterate Φ o j
    let p := exteriorTFIMRegionalProposal L B
    let t := Real.exp (A*(1+(R j:ℝ))^4)
    let P := exteriorDoubledHeatEuclidean hQ p t
    let Pc := exteriorDoubledHeatEuclidean hQc p t
    let T := entropyFlowTFIMResidualOperator L b K g A x r₀ j o
    let Tc := entropyFlowFactorCommutator Pc m
    ‖P-Pc‖≤ε →
    ‖entropyFlowSourcePartner hQ O-m‖≤δ →
    exteriorDoubledLocalCLM (S:Set _) Tc ∧ ‖T-Tc‖≤2*δ+2*‖m‖*ε := by
  intro R B S Q hQ Qc hQc Φ O p t P Pc T Tc hε hδ
  have hBS : B⊆S := fun y hy=>(mem_spinLightConeBall_iff_dist b x y ℓ).mpr
    (((mem_spinLightConeBall_iff_dist b x y (R j)).mp hy).trans_le hR)
  have ht : 0≤t := (Real.exp_pos _).le
  have hPc : exteriorDoubledLocalCLM (S:Set _) Pc :=
    exterior_tfim_common_cut_heat_local L b K g B S hBS t
  refine ⟨entropyFlowFactorCommutator_support hPc hm,?_⟩
  have hP : ‖P‖≤1 := by
    unfold P
    rw [exterior_doubled_heat_eq_generator_exp]
    exact exterior_doubled_generator_semigroup_contraction hQ p
      (fun a=>pauliProposals_isHermitian L _) (fun a=>norm_pauliProposals_spectral_le ..) t ht
  have he : T=entropyFlowFactorCommutator P (entropyFlowSourcePartner hQ O) := rfl
  rw [he]
  exact (entropyFlowFactorCommutator_diff P Pc (entropyFlowSourcePartner hQ O) m hP).trans
    (add_le_add (mul_le_mul_of_nonneg_left hδ (by norm_num))
      (mul_le_mul_of_nonneg_left hε (by positivity)))

end TFIMCKG
