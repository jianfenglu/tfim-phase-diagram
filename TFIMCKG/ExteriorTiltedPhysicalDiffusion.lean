module
public import TFIMCKG.ExteriorTiltedDiffusionRemainder
public import TFIMCKG.ExteriorTiltedHeatComparison
import all TFIMCKG.TransportHeatMatrix

/-! A physical low/high (6.6) interface with the canonical tilted
heat, removing the abstract stationarity and operator-contraction
suppliers. The finite low clock budget remains explicit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

private theorem exterior_tilt_complement_contract_matrix {G : Matrix n n ℂ}
    (hG : G.PosSemidef) (t : ℝ) (ht : 0≤t) :
    ‖1-purificationHeatP G t‖≤1 := by
  let h := hG.isHermitian
  let f : n→ℂ := fun i=> 1-(Real.exp (-t*h.eigenvalues i):ℂ)
  have heq : (1-purificationHeatP G t)=purificationHeatDiag h f := by
    rw [purificationHeatP_diag h,←map_one (purificationHeatDiag h),←map_sub] <;> rfl
  rw [heq,purificationHeatDiag_apply,←Matrix.star_eq_conjTranspose]
  have hU : (h.eigenvectorUnitary:Matrix n n ℂ)∈unitary (Matrix n n ℂ) :=
    h.eigenvectorUnitary.property
  have hU' : star (h.eigenvectorUnitary:Matrix n n ℂ)∈unitary (Matrix n n ℂ) :=
    Unitary.star_mem hU
  rw [CStarRing.norm_mul_mem_unitary _ hU',CStarRing.norm_mem_unitary_mul _ hU,
    Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  have hk := hG.eigenvalues_nonneg k
  have hle := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hk)
  have hp := (Real.exp_pos (-t*h.eigenvalues k)).le
  unfold f
  rw [← Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

theorem exterior_tilt_heat_complement_contraction {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀a,(p a).IsHermitian) (hn : ∀a,‖p a‖≤1)
    (t : ℝ) (ht : 0≤t) :
    ‖1-exteriorDoubledHeatEuclidean hQ p t‖≤1 := by
  rw [exteriorDoubledHeatEuclidean_eq_matrix,←map_one (Matrix.toEuclideanCLM (𝕜:=ℂ)),
    ←map_sub, Matrix.l2_opNorm_toEuclideanCLM]
  exact exterior_tilt_complement_contract_matrix (exteriorParentEuclideanMatrix_pos hQ p hp hn) t ht

private theorem exterior_tilt_heat_plus_norm {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀a,(p a).IsHermitian) (hn : ∀a,‖p a‖≤1)
    (t : ℝ) (ht : 0≤t) :
    ‖1+exteriorDoubledHeatEuclidean hQ p t‖≤2 := by
  have hP := exterior_doubled_generator_semigroup_contraction hQ p hp hn t ht
  rw [←exterior_doubled_heat_eq_generator_exp hQ p] at hP
  have h₁ : ‖(1:EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n))‖≤1 := ContinuousLinearMap.norm_id_le
  exact (norm_add_le _ _).trans ((add_le_add h₁ hP).trans_eq (by norm_num))

theorem exterior_tilted_physical_diffusion_remainder {L : ℕ}
    {Q Q₀ : SpinCutMatrix (Site L)} (hQ : Q.IsHermitian) (hQ₀ : Q₀.IsHermitian)
    (B : ℕ→Finset (Site L)) (t : ℕ→ℝ) (ht : ∀k,0≤t k)
    (D : ExteriorLROp (Site L)) (A : ℕ→ExteriorLROp (Site L))
    (N : ℕ) (d e : ℝ) (hd : 0≤d) (he : 0≤e)
    (c : ℕ→ℝ) (hc : ∀k,0≤c k) (hcSum : Summable c)
    (hA : ∀k,‖A k‖≤c k) :
    let Ω := gaussianVectorizeEquiv _ (gibbsSqrt Q₀ hQ₀)
    let P k := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (B k)) (t k)
    let P₀ k := exteriorDoubledHeatEuclidean hQ₀ (exteriorTFIMRegionalProposal L (B k)) (t k)
    (∀k<N,‖P₀ k-P k‖≤d) →
    (∀k<N,‖exteriorTiltCLMComm (P₀ k) D‖≤e) →
    let F k := ((1+P k)*A k*(1-P k)) (D Ω)
    ‖∑'k,F k‖≤
      (2*d*(∑ k∈Finset.range N,c k)+2*(∑'k,c (k+N)))*‖D Ω‖+
        2*e*(∑ k∈Finset.range N,c k) := by
  intro Ω P P₀ hStatic hFar
  have hΩq : ‖Ω‖^2=1 := by
    unfold Ω
    rw [gaussianVectorize_norm_sq,←Complex.ofReal_re (gaussianHSNormSq _),
      ←trace_conjTranspose_mul_eq_gaussianHSNormSq,(gibbsSqrt_posDef Q₀ hQ₀).isHermitian.eq,
      gibbsSqrt_mul_self,gibbsState_trace,Complex.one_re]
  have hΩ : ‖Ω‖≤1 := by nlinarith [norm_nonneg Ω]
  have hp (k : ℕ) (a : B k×Fin 3) : (exteriorTFIMRegionalProposal L (B k) a).IsHermitian :=
    pauliProposals_isHermitian L _
  have hn (k : ℕ) (a : B k×Fin 3) : ‖exteriorTFIMRegionalProposal L (B k) a‖≤1 :=
    norm_pauliProposals_spectral_le ..
  exact exterior_tilted_diffusion_remainder D A P P₀ Ω N d e hd he c hc hcSum hΩ hA
    (fun k=>exterior_tilt_heat_plus_norm hQ _ (hp k) (hn k) (t k) (ht k))
    (fun k=>exterior_tilt_heat_complement_contraction hQ _ (hp k) (hn k) (t k) (ht k))
    hStatic hFar (fun k _=>exterior_tilted_heat_fixes_gibbs hQ₀ _ (hp k) (t k))

end TFIMCKG
