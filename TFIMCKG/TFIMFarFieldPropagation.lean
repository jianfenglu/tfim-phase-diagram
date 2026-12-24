module
public import TFIMCKG.AmplifiedFarFieldCut
public import TFIMCKG.GaussianCutFilter

/-! Dimension- and tilt-independent true real-time and Gaussian
comparison for all three on-site proposals with an arbitrary idle register. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Interval
universe uExt
variable {m : Type uExt} [Fintype m] [DecidableEq m]

/-- The original TFIM Pauli light cone survives an unbounded joint
exterior tilt, even after physical embedding in a larger matrix algebra. -/
theorem tfim_tilted_pauliTime_cut_ball {L : ℕ} (b : Boundary) (K g : ℝ) (x : Site L)
    (r : ℕ) (hr : 0<r) (E : SpinCutMatrix (Site L) →⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E)
    (V : Matrix m m ℂ) (hV : V.IsHermitian)
    (hv : ∀A∈spinCutAlgebra (spinLightConeBall b x r : Set (Site L)),Commute V (E A))
    (a : Fin 3) (t : ℝ) :
    let M := max |K| |g|
    let S := spinLightConeBall b x r
    let A := pauliProposals L (x,a)
    ‖heisenbergTime (E (hamiltonian L b K g)+V) (E A) t - E (heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) A t)‖ ≤
      (2+10*M)*min 1 (Real.exp (-((r:ℝ)-1)+(1+20*M*Real.exp 1)*|t|)) := by
  intro M S A
  have hM : 0 ≤ M := (abs_nonneg K).trans (le_max_left _ _)
  have hA : A ∈ spinCutAlgebra ({x} : Set (Site L)) := by
    dsimp only [A]
    fin_cases a
    · exact pauliX_mem_spinCutAlgebra (Set.mem_singleton x)
    · exact pauliY_mem_spinCutAlgebra (Set.mem_singleton x)
    · exact pauliZ_mem_spinCutAlgebra (Set.mem_singleton x)
  have hnorm : ‖A‖ ≤ 1 := norm_pauliProposals_spectral_le L x a
  let d := fun j : CutTermLabel L b => (cutTermDistance x r j : ℝ)
  have hfar : ∀ j ∈ cutCrossingLabels b S, (r : ℝ)-1 ≤ d j := by
    intro j hj
    cases j with
    | inl y =>
      have he := Finset.inl_mem_disjSum.mp hj
      exact False.elim (Finset.notMem_empty _ he)
    | inr e =>
      have hcross := Finset.mem_subtype.mp (Finset.inr_mem_disjSum.mp hj)
      have he := cutTermDistance_ge_crossing b x r e.2 hcross
      change (r:ℝ)-1 ≤ (cutTermDistance x r (Sum.inr e : CutTermLabel L b) : ℝ)
      exact sub_le_iff_le_add.mpr (by exact_mod_cast he)
  have hregion : A ∈ spinCutAlgebra (S : Set _) := by
    apply Algebra.adjoin_mono (s := {P | ∃ y ∈ ({x} : Set (Site L)), P = pauliX y ∨ P = pauliZ y}) _ hA
    rintro P ⟨y,hy,hP⟩
    exact ⟨y,(Set.singleton_subset_iff.mpr (mem_spinLightConeBall_center b x hr)) hy,hP⟩
  have hraw := tfim_tilted_realTimeCut_boundary b K g S E he V hV hv A hregion t
    ((5:ℝ)*(2*M*‖A‖)*Real.exp ((10*(2*M)*Real.exp 1)*|t| - 1*((r:ℝ)-1))) (by
    intro s hs
    have hdeg (j : CutTermLabel L b) : (Finset.univ.filter
        (fun i => j ∈ spinTouch (cutActiveLabels b S) cutTermSupport i)).card ≤ 10 := by
      apply le_trans (Finset.card_le_card _) (card_cutTerm_overlap_le_ten j)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2⟩
    have h := spinComm_exp_lightCone_set (cutActiveLabels b S) cutTermSupport (cutTermMatrix K g) x A
      (cutTerm_mem_support K g) (cutTerm_isHermitian K g) hA M hM (cutTerm_norm_le K g)
      10 hdeg d (fun j hj => by simp [d, cutTermDistance_zero_of_mem r hj])
      (fun i j hj => by dsimp only [d]; exact_mod_cast cutTermDistance_step x r i j (Finset.mem_filter.mp hj).2)
      1 zero_le_one s (cutCrossingLabels b S) ((r:ℝ)-1) hfar
    rw [activeHamiltonian_eq_interior, sum_cutCrossingLabels b S
      (fun X => lightConeComm (spinInteriorHamiltonian (bonds L b) S K g) X A s)] at h
    apply h.trans
    have hcoef : (((Finset.univ : Finset (CutTermLabel L b)).filter fun j => x ∈ cutTermSupport j).card : ℝ) ≤ 5 := by
      exact_mod_cast card_cutTermLabel_incident b x
    have htime : (10*(2*M)*Real.exp 1)*|s| ≤ (10*(2*M)*Real.exp 1)*|t| := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases mem_uIcc.mp hs with ⟨h0,h1⟩|⟨h0,h1⟩
      · simpa only [abs_of_nonneg h0,abs_of_nonneg (h0.trans h1)] using h1
      · simpa only [abs_of_nonpos h1,abs_of_nonpos (h0.trans h1)] using neg_le_neg h0
    norm_num only [Nat.cast_ofNat] at *
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity))
      (Real.exp_le_exp.mpr (sub_le_sub_right htime _)) (Real.exp_pos _).le (by positivity))
  have hshort : ‖heisenbergTime (E (hamiltonian L b K g)+V) (E A) t - E (heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) A t)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_heisenbergTime_spectral _ _ ((physicalEmbedding_hermitian E (hamiltonian_isHermitian _ _ _ _)).add hV), NonUnitalStarAlgHom.norm_map E he,NonUnitalStarAlgHom.norm_map E he,
      norm_heisenbergTime_spectral _ _ (isHermitian_spinInteriorHamiltonian _ _ _ _)]
    linarith
  have hD : 0 ≤ 2+10*M := by positivity
  rw [mul_min_of_nonneg _ _ hD, mul_one]
  apply le_min (hshort.trans (by linarith))
  let v := (10:ℝ)*(2*M)*Real.exp 1
  have hcoef : (5:ℝ)*(2*M*‖A‖) ≤ 2+10*M := by
    have ha := mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hM)
    linarith
  change _ ≤ |t| * ((5:ℝ)*(2*M*‖A‖) * Real.exp (v*|t| - 1*((r:ℝ)-1))) at hraw
  refine hraw.trans ?_
  calc
    _ ≤ Real.exp |t| * ((2+10*M)*Real.exp (v*|t| - 1*((r:ℝ)-1))) := by
      apply mul_le_mul
      · linarith [Real.add_one_le_exp |t|]
      · exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      · positivity
      · exact (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      dsimp [v]
      ring

end TFIMCKG
