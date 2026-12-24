module
public import TFIMCKG.ExteriorClockRealTime
public import TFIMCKG.ExteriorTruncatedEndpoints
public import TFIMCKG.ExteriorWordApproximation

/-! Actual word-in-TFIM version of the local modular control. All input
factor, tail, window and support estimates are discharged for the
literal Gaussian sampler, with explicit size dependence. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

def exteriorTFIMRegionalProposal (L : ℕ) (B : Finset (Site L)) (j : B × Fin 3) : SpinCutMatrix (Site L) :=
  pauliProposals L (j.1.1,j.2)

theorem exterior_regionalProposal_mem (L : ℕ) (B : Finset (Site L)) (j : B × Fin 3) :
    exteriorTFIMRegionalProposal L B j ∈ spinCutAlgebra ({j.1.1}:Set _) := by
  obtain ⟨x,i⟩ := j
  fin_cases i
  · exact pauliX_mem_spinCutAlgebra (Set.mem_singleton _)
  · exact pauliY_mem_spinCutAlgebra (Set.mem_singleton _)
  · exact pauliZ_mem_spinCutAlgebra (Set.mem_singleton _)

def exteriorClockProposalScale : ℝ :=
  ‖(gaussianNormalization:ℂ)‖ * (∫ t : ℝ,Real.exp (-t^2))

def exteriorClockTailConstant (K g : ℝ) : ℝ :=
  let s := exteriorProposalRadius K g
  |(2*Real.pi*gaussianNormalization)⁻¹| *(Real.exp (s^2)*(2*exteriorClockProposalScale))*
    (∫ z : ℝ,Real.exp (-(s/2)* |z|))

def exteriorClockTruncError (K g W : ℝ) : ℝ :=
  exteriorClockTailConstant K g * Real.exp (-(exteriorProposalRadius K g/2)*W)

def exteriorClockEndpointCap (W : ℝ) : ℝ :=
  max 1 (|(2*Real.pi*gaussianNormalization)⁻¹| *(2*W)*exteriorClockProposalScale*Real.exp (W/2+1/4))

theorem exterior_regionalProposal_trunc_error (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g W : ℝ)
    (j : B × Fin 3) :
    ‖exteriorTFIMRegionalProposal L B j -
      exteriorTruncatedProposal (hamiltonian L b K g) (exteriorTFIMRegionalProposal L B j) W‖ ≤
      exteriorClockTruncError K g W := by
  let Q := hamiltonian L b K g
  let S := exteriorTFIMRegionalProposal L B j
  let a := exteriorProposalRadius K g
  let T := Real.exp (a^2)*(2*exteriorClockProposalScale)
  have hT : 0≤T := by unfold T exteriorClockProposalScale;positivity
  have hb (z : ℝ) : ‖gaussianJump Q S z‖≤T*Real.exp (-a* |z|) := by
    have h := exterior_tfim_exponential_proposal_tail L b K g j.1.1 S
      (exterior_regionalProposal_mem L B j) z
    have hS : ‖S‖≤1 := norm_pauliProposals_spectral_le L _ _
    dsimp only at h
    rw [Real.exp_add] at h
    apply h.trans
    dsimp [T,exteriorClockProposalScale,a]
    calc
      _ ≤ (Real.exp (-exteriorProposalRadius K g* |z|)*Real.exp ((exteriorProposalRadius K g)^2))*
           ((‖(gaussianNormalization:ℂ)‖*(2*1))*(∫t:ℝ,Real.exp (-t^2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hS (by norm_num)) (norm_nonneg _)) (integral_nonneg fun _=>by positivity))
          (by positivity)
      _ = _ := by ring
  have h := exterior_gaussian_truncation_error (hamiltonian_isHermitian L b K g) S
    (W:=W) (exteriorProposalRadius_pos K g) hT hb
  exact h.trans_eq (by unfold exteriorClockTruncError exteriorClockTailConstant T a;ring)

theorem exterior_regionalProposal_endpoints (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g : ℝ)
    {W : ℝ} (hW : 0≤W) (j : B × Fin 3) :
    let Q := hamiltonian L b K g
    let A := exteriorTruncatedProposal Q (exteriorTFIMRegionalProposal L B j) W
    ‖A‖≤exteriorClockEndpointCap W ∧ ‖exteriorImaginaryHalf Q A‖≤exteriorClockEndpointCap W := by
  let S := exteriorTFIMRegionalProposal L B j
  have hS : ‖S‖≤1 := norm_pauliProposals_spectral_le L _ _
  obtain ⟨h₁,h₂⟩ := exteriorTruncated_endpoints_bound (hamiltonian_isHermitian L b K g) S hW
  have hb : ‖(gaussianNormalization:ℂ)‖*‖S‖*(∫t:ℝ,Real.exp (-t^2)) ≤ exteriorClockProposalScale := by
    unfold exteriorClockProposalScale
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _=>by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hS (norm_nonneg (gaussianNormalization:ℂ))
  have h : |(2*Real.pi*gaussianNormalization)⁻¹| *(2*W)*
    (‖(gaussianNormalization:ℂ)‖*‖S‖*(∫t:ℝ,Real.exp (-t^2)))*Real.exp (W/2+1/4) ≤
      exteriorClockEndpointCap W :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)).trans
      (le_max_right _ _)
  exact ⟨h₁.trans h,h₂.trans h⟩

theorem exterior_clockTruncError_nonneg (K g W : ℝ) : 0≤exteriorClockTruncError K g W := by
  unfold exteriorClockTruncError exteriorClockTailConstant exteriorClockProposalScale
  positivity

theorem exterior_tfim_word_clock {m : ℕ} (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g t : ℝ)
    (u : Fin m ↪ B × Fin 3) (r : FaithfulDensityMatrix (SpinConfig (Site L))) {W w : ℝ}
    (hW : 0≤W) (hw : 0<w) (hw₁ : w≤1) :
    let Q := hamiltonian L b K g
    let p := exteriorTFIMRegionalProposal L B
    let X := (List.ofFn fun j => p (u j)).prod
    let ε := exteriorClockTruncError K g W
    let e := (m:ℝ)*ε*(1+ε)^m+10*max |K| |g| *(B.card:ℝ)*w
    let c := exteriorClockEndpointCap W
    let d := c^(2*m)*(m:ℝ)*(|(2*Real.pi*gaussianNormalization)⁻¹| *
      (Real.sqrt (2*W)*Real.exp ((W+1)^2/4)))^2
    cutHSNorm ((heisenbergTime Q X t-heisenbergTime (matrixLog r.matrix r.posDef) X (-t))*CFC.sqrt r.matrix)
      ≤2*e+Real.sqrt ((exteriorClockStripConstant t)^2*d*
        gaussianParentForm Q p (CFC.sqrt r.matrix)/(2*w)) := by
  intro Q p X ε e c d
  let A := (List.ofFn fun j => exteriorTruncatedProposal Q (p (u j)) W).prod
  let V := List.ofFn fun j : Fin m=> (p (u j),exteriorTruncatedProposal Q (p (u j)) W)
  have hε : 0≤ε := exterior_clockTruncError_nonneg K g W
  have hXA : ‖X-A‖≤(m:ℝ)*ε*(1+ε)^m := by
    have hV (M : SpinCutMatrix (Site L) × SpinCutMatrix (Site L)) (hM : M∈V) :
        ‖M.1‖≤1 ∧ ‖M.1-M.2‖≤ε := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hM
      exact ⟨norm_pauliProposals_spectral_le L _ _, exterior_regionalProposal_trunc_error L B b K g W _⟩
    simpa only [V,X,A,List.map_ofFn,List.length_ofFn,Function.comp_def] using exterior_approximate_word V hε hV
  have hpn (j : Fin m) : ‖p (u j)‖≤1 := norm_pauliProposals_spectral_le L _ _
  have hXn : ‖X‖≤1 := by
    simpa using exterior_word_prod_norm (List.ofFn fun j : Fin m=>p (u j)) (c:=1) le_rfl
      (fun M hM=> by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hM;exact hpn j)
  have hX : X∈spinCutAlgebra (B:Set _) := by
    apply Subalgebra.list_prod_mem
    intro M hM
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hM
    exact exterior_spinCut_mono (Set.singleton_subset_iff.mpr (u j).1.2)
      (exterior_regionalProposal_mem L B (u j))
  have hR : 0≤10*max |K| |g| *(B.card:ℝ) := by positivity
  have he : 0≤e := by unfold e; positivity
  apply exterior_truncatedWord_modular_mismatch (X:=X) (hamiltonian_isHermitian L b K g) p u r t hW
    (le_max_left _ _) hw hw₁ he (fun j=>exterior_regionalProposal_endpoints L B b K g hW (u j))
  change ∀ v∈Icc (-w) w, ‖heisenbergTime Q A v-X‖≤e
  intro v hv
  apply (exterior_heisenbergTime_sub_add Q X A (hamiltonian_isHermitian L b K g) v).trans
  rw [norm_sub_rev A X]
  have hcomm := exterior_tfim_ad_growth L b K g 1 B X hX
  simp only [pow_one,Nat.ascFactorial_succ,Nat.ascFactorial_zero,Nat.zero_add,Nat.mul_one,exteriorAd_apply] at hcomm
  apply add_le_add hXA
  exact (mul_le_mul_of_nonneg_right hcomm (abs_nonneg _)).trans
    (mul_le_mul (mul_le_of_le_one_right hR hXn) (abs_le.mpr hv) (abs_nonneg _) hR)

end TFIMCKG
