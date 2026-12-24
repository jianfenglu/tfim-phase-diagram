module
public import TFIMCKG.ExteriorPhysicalWordClock
public import TFIMCKG.GaussianPhysicalNaturality

/-! Move only the physical clock coefficients through an injective
star embedding. The input density on the augmented register is arbitrary
and may be entangled with an idle reference. No Hilbert-Schmidt norm of an
embedded state or idle dimension is used in the inequality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

theorem exterior_regional_trunc_natural
    (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix a a ℂ) (hE : Function.Injective E)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S : Matrix n n ℂ) (W : ℝ) :
    E (exteriorTruncatedProposal Q S W)=exteriorTruncatedProposal (E Q) (E S) W := by
  let T := E.toAlgHom.toLinearMap.toContinuousLinearMap
  have hJ : IntegrableOn (gaussianJump Q S) (Icc (-W) W) :=
    (continuous_gaussianJump_frequency hQ S).continuousOn.integrableOn_compact isCompact_Icc
  unfold exteriorTruncatedProposal exteriorSpectralWindowIntegral
  simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul]
  change _ • T (∫ z in Icc (-W) W,gaussianJump Q S z)=_
  rw [←T.integral_comp_comm hJ]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  exact physicalEmbedding_gaussianJump E hE Q S z

theorem exterior_regional_imaginary_natural
    (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix a a ℂ)
    (Q S : Matrix n n ℂ) :
    E (exteriorImaginaryHalf Q S)=exteriorImaginaryHalf (E Q) (E S) := by
  have hE : Continuous E := E.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  simp only [exteriorImaginaryHalf,map_mul,NormedSpace.map_exp E hE,map_smul]

theorem exterior_regional_idle_word_clock [Nonempty a] {m : ℕ}
    (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g t : ℝ)
    (J : SpinCutMatrix (Site L)→⋆ₐ[ℂ]Matrix a a ℂ) (hJ : Function.Injective J)
    (u : Fin m ↪ B × Fin 3) (r : FaithfulDensityMatrix a) {W w : ℝ}
    (hW : 0≤W) (hw : 0<w) (hw₁ : w≤1) :
    let Q := J (hamiltonian L b K g)
    let p := fun j=>J (exteriorTFIMRegionalProposal L B j)
    let X := (List.ofFn fun j=>p (u j)).prod
    let ε := exteriorClockTruncError K g W
    let e := (m:ℝ)*ε*(1+ε)^m+10*max |K| |g| *(B.card:ℝ)*w
    let c := exteriorClockEndpointCap W
    let d := c^(2*m)*(m:ℝ)*(|(2*Real.pi*gaussianNormalization)⁻¹| *
      (Real.sqrt (2*W)*Real.exp ((W+1)^2/4)))^2
    cutHSNorm ((heisenbergTime Q X t-heisenbergTime (matrixLog r.matrix r.posDef) X (-t))*CFC.sqrt r.matrix)
      ≤2*e+Real.sqrt ((exteriorClockStripConstant t)^2*d*
        gaussianParentForm Q p (CFC.sqrt r.matrix)/(2*w)) := by
  intro Q p X ε e c d
  let Q₀ := hamiltonian L b K g
  let p₀ := exteriorTFIMRegionalProposal L B
  let X₀ := (List.ofFn fun j=>p₀ (u j)).prod
  let A := (List.ofFn fun j => exteriorTruncatedProposal Q (p (u j)) W).prod
  let V := List.ofFn fun j : Fin m=> (p (u j),exteriorTruncatedProposal Q (p (u j)) W)
  have hQ₀ : Q₀.IsHermitian := hamiltonian_isHermitian L b K g
  have hQ : Q.IsHermitian := physicalEmbedding_hermitian J hQ₀
  have hNorm (S : SpinCutMatrix (Site L)) : ‖J S‖=‖S‖ :=
    NonUnitalStarAlgHom.norm_map J hJ S
  have hT (i : B×Fin 3) : J (exteriorTruncatedProposal Q₀ (p₀ i) W)=exteriorTruncatedProposal Q (p i) W :=
    exterior_regional_trunc_natural J hJ hQ₀ (p₀ i) W
  have hP (j : B×Fin 3) : ‖p j‖≤1 := (hNorm (p₀ j)).trans_le (norm_pauliProposals_spectral_le ..)
  have hε : 0≤ε := exterior_clockTruncError_nonneg K g W
  have hXA : ‖X-A‖≤(m:ℝ)*ε*(1+ε)^m := by
    have hV (M : Matrix a a ℂ × Matrix a a ℂ) (hM : M∈V) :
        ‖M.1‖≤1 ∧ ‖M.1-M.2‖≤ε := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hM
      refine ⟨hP _,?_⟩
      change ‖J (p₀ (u j))-exteriorTruncatedProposal Q (p (u j)) W‖≤ε
      rw [←hT,←map_sub,hNorm]
      exact exterior_regionalProposal_trunc_error L B b K g W (u j)
    simpa only [V,X,A,List.map_ofFn,List.length_ofFn,Function.comp_def] using exterior_approximate_word V hε hV
  have hEnd (j : Fin m) : ‖exteriorTruncatedProposal Q (p (u j)) W‖≤c ∧
      ‖exteriorImaginaryHalf Q (exteriorTruncatedProposal Q (p (u j)) W)‖≤c := by
    rw [←hT,←exterior_regional_imaginary_natural J,hNorm,hNorm]
    exact exterior_regionalProposal_endpoints L B b K g hW (u j)
  have hXJ : X=J X₀ := by
    simp only [X,X₀,map_list_prod,List.map_ofFn,Function.comp_def,p,p₀]
  have hX₀n : ‖X₀‖≤1 := by
    let l := List.ofFn fun j : Fin m=>p₀ (u j)
    have hnorm (P : SpinCutMatrix (Site L)) (hP' : P∈l) : ‖P‖≤1 := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hP'
      exact hP (u j) |> fun h=> (hNorm (p₀ (u j))).ge.trans h
    simpa only [one_pow] using exterior_word_prod_norm l (c:=1) le_rfl hnorm
  have hX₀ : X₀∈spinCutAlgebra (B:Set _) := by
    apply Subalgebra.list_prod_mem
    intro M hM
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hM
    exact exterior_spinCut_mono (Set.singleton_subset_iff.mpr (u j).1.2)
      (exterior_regionalProposal_mem L B (u j))
  have hR : 0≤10*max |K| |g| *(B.card:ℝ) := by positivity
  have he : 0≤e := by unfold e; positivity
  apply exterior_truncatedWord_modular_mismatch (X:=X) hQ p u r t hW
    (le_max_left _ _) hw hw₁ he hEnd
  change ∀ v∈Icc (-w) w, ‖heisenbergTime Q A v-X‖≤e
  intro v hv
  apply (exterior_heisenbergTime_sub_add Q X A hQ v).trans
  rw [norm_sub_rev A X]
  have hcomm := exterior_tfim_ad_growth L b K g 1 B X₀ hX₀
  simp only [pow_one,Nat.ascFactorial_succ,Nat.ascFactorial_zero,Nat.zero_add,Nat.mul_one,exteriorAd_apply] at hcomm
  have hIdent : Q*X-X*Q=J (Q₀*X₀-X₀*Q₀) := by
    rw [hXJ,map_sub,map_mul,map_mul]
  apply add_le_add hXA
  rw [hIdent,hNorm]
  exact (mul_le_mul_of_nonneg_right hcomm (abs_nonneg _)).trans
    (mul_le_mul (mul_le_of_le_one_right hR hX₀n) (abs_le.mpr hv) (abs_nonneg _) hR)

end TFIMCKG
