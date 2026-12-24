module

public import TFIMCKG.SpinLightCone
public import TFIMCKG.SpinCutGeometry

/-! # Physical TFIM propagation across a spatial cut
Indexing, norm, Hermiticity and overlap estimates for the exact Hamiltonian
are discharged here. A geometric distance profile supplies the remaining
static input. Neither a finite-volume commutator nor a light cone is assumed. -/

@[expose] public noncomputable section

namespace TFIMCKG
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Interval

def cutActiveLabels {L : ℕ} (b : Boundary) (S : Finset (Site L)) : Finset (CutTermLabel L b) :=
  S.disjSum (((bonds L b).filter (fun e => e ⊆ S)).subtype (· ∈ bonds L b))

def cutCrossingLabels {L : ℕ} (b : Boundary) (S : Finset (Site L)) : Finset (CutTermLabel L b) :=
  (∅ : Finset (Site L)).disjSum ((spinCrossingBonds (bonds L b) S).subtype (· ∈ bonds L b))

theorem activeHamiltonian_eq_interior {L : ℕ} (b : Boundary) (K g : ℝ) (S : Finset (Site L)) :
    spinActiveHamiltonian (cutActiveLabels b S) (cutTermMatrix K g) =
      spinInteriorHamiltonian (bonds L b) S K g := by
  simp only [spinActiveHamiltonian, cutActiveLabels, Finset.sum_disjSum, cutTermMatrix,
    spinInteriorHamiltonian, Finset.sum_subtype_of_mem _ fun _ he => (Finset.mem_filter.mp he).1]
  exact add_comm _ _

theorem sum_cutCrossingLabels {L : ℕ} (b : Boundary) (S : Finset (Site L))
    (f : SpinCutMatrix (Site L) → ℝ) (K g : ℝ) :
    (∑ i ∈ cutCrossingLabels b S, f (cutTermMatrix K g i)) =
      ∑ e ∈ spinCrossingBonds (bonds L b) S, f (cutBondTerm K e) := by
  simp only [cutCrossingLabels, Finset.sum_disjSum, Finset.sum_empty, zero_add, cutTermMatrix]
  apply Finset.sum_subtype_of_mem (fun e => f (cutBondTerm K e))
  intro _ he
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1

theorem cutTerm_mem_support {L : ℕ} {b : Boundary} (K g : ℝ) (i : CutTermLabel L b) :
    cutTermMatrix K g i ∈ spinCutAlgebra (cutTermSupport i : Set (Site L)) := by
  cases i with
  | inl i =>
    apply (spinCutAlgebra (↑({i} : Finset (Site L)) : Set (Site L))).smul_mem
    exact pauliX_mem_spinCutAlgebra (Finset.mem_singleton_self _)
  | inr e => exact (spinCutAlgebra (e.1 : Set (Site L))).smul_mem (spinCutBond_mem le_rfl) _

theorem cutTerm_isHermitian {L : ℕ} {b : Boundary} (K g : ℝ) (i : CutTermLabel L b) :
    (cutTermMatrix K g i).IsHermitian := by
  cases i with
  | inl i =>
    apply Matrix.IsHermitian.smul (show (pauliX i).IsHermitian from pauliX_conjTranspose i)
    simp [IsSelfAdjoint]
  | inr i =>
    apply Matrix.IsHermitian.smul
    · apply Matrix.isHermitian_diagonal_of_self_adjoint
      unfold IsSelfAdjoint
      ext s
      simp
    · simp [IsSelfAdjoint]

theorem cutTerm_norm_le {L : ℕ} {b : Boundary} (K g : ℝ) (i : CutTermLabel L b) :
    ‖cutTermMatrix K g i‖ ≤ max |K| |g| := by
  cases i with
  | inl i => simp [cutTermMatrix, norm_cutFieldTerm_spectral]
  | inr e => simp [cutTermMatrix, norm_cutBondTerm_spectral]

private theorem abs_le_of_between {s t : ℝ} (hs : s ∈ uIcc 0 t) : |s| ≤ |t| := by
  rcases mem_uIcc.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simpa only [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)] using h1
  · simpa only [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1)] using neg_le_neg h0

/-- Joint exponential propagation estimate for any singleton source and cut
region containing it. No factor in the cut perimeter occurs. -/
theorem tfim_realTimeCut_exp_of_distance {L : ℕ} (b : Boundary) (K g : ℝ)
    (S : Finset (Site L)) (x : Site L) (hx : x ∈ S) (A : SpinCutMatrix (Site L))
    (hA : A ∈ spinCutAlgebra ({x} : Set (Site L)))
    (d : CutTermLabel L b → ℝ)
    (hd0 : ∀ i, x ∈ cutTermSupport i → d i = 0)
    (hstep : ∀ i j, ¬Disjoint (cutTermSupport i) (cutTermSupport j) → d i ≤ d j + 1)
    (r : ℝ) (hfar : ∀ i ∈ cutCrossingLabels b S, r ≤ d i)
    (μ : ℝ) (hμ : 0 ≤ μ) (t : ℝ) :
    let M := max |K| |g|
    let v := (10:ℝ)*(2*M)*Real.exp μ
    ‖heisenbergTime (hamiltonian L b K g) A t -
      heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) A t‖ ≤
      |t| * ((5:ℝ)*(2*M*‖A‖)*Real.exp (v*|t| - μ*r)) := by
  intro M v
  have hM : 0 ≤ M := (abs_nonneg K).trans (le_max_left _ _)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hregion : A ∈ spinCutAlgebra (S : Set _) := by
    apply Algebra.adjoin_mono (s := {P | ∃ y ∈ ({x} : Set (Site L)), P = pauliX y ∨ P = pauliZ y})
      _ hA
    rintro P ⟨y, hy, hP⟩
    exact ⟨y, (Set.singleton_subset_iff.mpr hx) hy, hP⟩
  apply norm_tfim_realTimeCut_le_crossing_joint L b K g S A hregion
  intro s hs
  have hdeg (j : CutTermLabel L b) : (Finset.univ.filter
      (fun i => j ∈ spinTouch (cutActiveLabels b S) cutTermSupport i)).card ≤ 10 := by
    apply le_trans (Finset.card_le_card _) (card_cutTerm_overlap_le_ten j)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2⟩
  have h := spinComm_exp_lightCone_set (cutActiveLabels b S) cutTermSupport (cutTermMatrix K g) x A
    (cutTerm_mem_support K g) (cutTerm_isHermitian K g) hA M hM (cutTerm_norm_le K g)
    10 hdeg d hd0 (fun i j hj => hstep i j (Finset.mem_filter.mp hj).2)
    μ hμ s (cutCrossingLabels b S) r hfar
  rw [activeHamiltonian_eq_interior, sum_cutCrossingLabels b S
    (fun X => lightConeComm (spinInteriorHamiltonian (bonds L b) S K g) X A s)] at h
  apply h.trans
  have hcoef : (((Finset.univ : Finset (CutTermLabel L b)).filter fun j => x ∈ cutTermSupport j).card : ℝ) ≤ 5 := by
    exact_mod_cast card_cutTermLabel_incident b x
  have htime : v*|s| ≤ v*|t| := mul_le_mul_of_nonneg_left (abs_le_of_between hs) hv
  norm_num only [Nat.cast_ofNat] at *
  exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity))
    (Real.exp_le_exp.mpr (sub_le_sub_right htime _)) (Real.exp_pos _).le (by positivity)

/-- Uniform real-time exponential locality of all three actual single-site
Pauli evolutions, for either free or periodic square and every positive cut
radius. `r-1` is the nearest possible distance of a crossing bond. -/
theorem tfim_pauli_realTimeCut_ball (L : ℕ) (b : Boundary) (K g : ℝ) (x : Site L)
    (r : ℕ) (hr : 0 < r) (a : Fin 3) (t : ℝ) :
    let M := max |K| |g|
    let S := spinLightConeBall b x r
    let A := pauliProposals L (x,a)
    ‖heisenbergTime (hamiltonian L b K g) A t -
        heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) A t‖ ≤
      (2+10*M) * min 1 (Real.exp (-((r:ℝ)-1) + (1+20*M*Real.exp 1)*|t|)) := by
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
  have hraw := tfim_realTimeCut_exp_of_distance b K g S x (mem_spinLightConeBall_center b x hr)
    A hA d (fun j hj => by simp [d, cutTermDistance_zero_of_mem r hj])
    (fun i j h => by dsimp only [d]; exact_mod_cast cutTermDistance_step x r i j h)
    ((r:ℝ)-1) hfar 1 zero_le_one t
  have hshort : ‖heisenbergTime (hamiltonian L b K g) A t -
        heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) A t‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_heisenbergTime_spectral _ _ (hamiltonian_isHermitian _ _ _ _),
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
