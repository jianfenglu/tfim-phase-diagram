module

public import TFIMCKG.OrderedWitness
public import TFIMCKG.GibbsSquareRoot

/-! The Gibbs vector and Rayleigh witness in §4.1 on the actual doubled
computational spin space. Cut locality and stable witnesses are still inputs. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix Matrix.Norms.L2Operator ComplexInnerProductSpace ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "euclidAct" => Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- The physical matrix of the doubled reference vector is the Gibbs square root. -/
def orderedGibbsVector (Q : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) (hQ : Q.IsHermitian) :
    EuclideanSpace ℂ (DoubledSpin ι) :=
  WithLp.toLp 2 fun u => gibbsSqrt Q hQ u.1 u.2

/-- Diagonal Born mass of a spin configuration in the actual quantum Gibbs state. -/
def orderedGibbsMass (Q : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) (hQ : Q.IsHermitian)
    (s : SpinConfig ι) : ℝ := (gibbsState Q hQ s s).re

/-- The mass of configurations where the witness is not certified stable. -/
def orderedGibbsBadMass (Q : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) (hQ : Q.IsHermitian)
    (good : Set (SpinConfig ι)) : ℝ := by
  classical
  exact ∑ s, if s ∈ good then 0 else orderedGibbsMass Q hQ s

/-- Real indicator of the uncertified configurations, used as a diagonal observable. -/
def orderedWitnessBadIndicator (good : Set (SpinConfig ι)) (s : SpinConfig ι) : ℝ := by
  classical
  exact if s ∈ good then 0 else 1

variable {Q : Matrix (SpinConfig ι) (SpinConfig ι) ℂ}

private theorem normSq_row_gibbsSqrt (hQ : Q.IsHermitian) (s : SpinConfig ι) :
    ∑ t, ‖gibbsSqrt Q hQ s t‖^2 = orderedGibbsMass Q hQ s := by
  let R := gibbsSqrt Q hQ
  have hR : Rᴴ = R := (gibbsSqrt_posDef Q hQ).isHermitian.eq
  have hsymm (t : SpinConfig ι) : star (R s t) = R t s :=
    congrArg (fun M : Matrix (SpinConfig ι) (SpinConfig ι) ℂ => M t s) hR
  unfold orderedGibbsMass
  rw [← gibbsSqrt_mul_self Q hQ]
  change ∑ t, ‖R s t‖^2 = ((R*R) s s).re
  simp only [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← hsymm t, mul_comm, Complex.sq_norm]
  change Complex.normSq (R s t) = (((starRingEnd ℂ) (R s t)) * R s t).re
  exact congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := R s t))

theorem orderedGibbsMass_nonneg (hQ : Q.IsHermitian) (s : SpinConfig ι) :
    0 ≤ orderedGibbsMass Q hQ s := by
  rw [← normSq_row_gibbsSqrt hQ]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem orderedGibbsMass_sum (hQ : Q.IsHermitian) : ∑ s, orderedGibbsMass Q hQ s = 1 := by
  simp only [orderedGibbsMass, ← Complex.re_sum]
  change (gibbsState Q hQ).trace.re = 1
  rw [gibbsState_trace Q hQ, Complex.one_re]

theorem orderedGibbsBadMass_nonneg (hQ : Q.IsHermitian) (good : Set (SpinConfig ι)) :
    0 ≤ orderedGibbsBadMass Q hQ good := by
  classical
  unfold orderedGibbsBadMass
  exact Finset.sum_nonneg (fun i _ => by split <;> simp [orderedGibbsMass_nonneg hQ])

/-- Mass of the bad set is the trace of its physical projector times the Gibbs state. -/
theorem orderedGibbsBadMass_eq_trace (hQ : Q.IsHermitian) (good : Set (SpinConfig ι)) :
    orderedGibbsBadMass Q hQ good =
      (gibbsState Q hQ * Matrix.diagonal (fun s : SpinConfig ι =>
        (orderedWitnessBadIndicator good s : ℂ))).trace.re := by
  classical
  unfold orderedGibbsBadMass
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ∈ good <;> simp [hs, orderedGibbsMass, orderedWitnessBadIndicator]

/-- The squared norm of the actual witness vector equals its Born second moment. -/
theorem orderedGibbsVector_witness_norm_sq (hQ : Q.IsHermitian) (F : SpinConfig ι → ℝ) :
    ‖euclidAct (witnessLeft F) (orderedGibbsVector Q hQ)‖^2 =
      ∑ s, F s^2 * orderedGibbsMass Q hQ s := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Matrix.ofLp_toEuclideanCLM, witnessLeft, orderedGibbsVector,
    Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum, normSq_row_gibbsSqrt hQ]

/-- The overlap of the actual witness vector and the Gibbs vector equals the
Born mean of the witness, so centered witnesses are orthogonal. -/
theorem orderedGibbsVector_witness_inner (hQ : Q.IsHermitian) (F : SpinConfig ι → ℝ) :
    ⟪orderedGibbsVector Q hQ, euclidAct (witnessLeft F) (orderedGibbsVector Q hQ)⟫ =
      ((∑ s, F s * orderedGibbsMass Q hQ s : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Matrix.ofLp_toEuclideanCLM, witnessLeft, orderedGibbsVector, WithLp.ofLp_toLp,
    Matrix.mulVec_diagonal, RCLike.inner_apply, mul_assoc, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum, ← normSq_row_gibbsSqrt hQ, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]

/-- The Born overlap is precisely the trace of the physical diagonal witness. -/
theorem orderedGibbsVector_witness_inner_eq_trace (hQ : Q.IsHermitian) (F : SpinConfig ι → ℝ) :
    ⟪orderedGibbsVector Q hQ, euclidAct (witnessLeft F) (orderedGibbsVector Q hQ)⟫ =
      (gibbsState Q hQ * Matrix.diagonal (fun s => (F s : ℂ))).trace := by
  rw [orderedGibbsVector_witness_inner hQ, Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro s _
  have hdiag : (orderedGibbsMass Q hQ s : ℂ) = gibbsState Q hQ s s := by
    have hp : 0 < gibbsState Q hQ s s := (gibbsState_posDef Q hQ).diag_pos
    exact Complex.ext rfl (Complex.pos_iff.mp hp).2
  rw [hdiag, mul_comm]

/-- The vectorization of the Gibbs square root has Hilbert–Schmidt norm one. -/
theorem orderedGibbsVector_norm (hQ : Q.IsHermitian) : ‖orderedGibbsVector Q hQ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [orderedGibbsVector, WithLp.ofLp_toLp, normSq_row_gibbsSqrt hQ,
    orderedGibbsMass_sum hQ, one_pow]

omit [DecidableEq ι] in
private theorem witnessBadProjection_eq_witnessLeft (good : Set (SpinConfig ι)) :
    witnessBadProjection good = witnessLeft (orderedWitnessBadIndicator good) := by
  classical
  unfold witnessLeft witnessBadProjection
  congr 1
  funext a
  by_cases ha : a.1 ∈ good <;> simp [ha, orderedWitnessBadIndicator]

/-- The bad component of the normalized Gibbs vector has squared norm exactly
the bad Born mass, as used in the local variational bound. -/
theorem orderedGibbsVector_badProjection_norm_sq (hQ : Q.IsHermitian) (good : Set (SpinConfig ι)) :
    ‖euclidAct (witnessBadProjection good) (orderedGibbsVector Q hQ)‖^2 =
      orderedGibbsBadMass Q hQ good := by
  classical
  rw [witnessBadProjection_eq_witnessLeft, orderedGibbsVector_witness_norm_sq hQ]
  unfold orderedGibbsBadMass
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ∈ good <;> simp [hs, orderedWitnessBadIndicator]

/-- Unit modulus of the stable witness on the good set lower bounds its
squared reference norm by the good Born mass. -/
theorem orderedGibbsVector_witness_norm_sq_ge (hQ : Q.IsHermitian) (good : Set (SpinConfig ι))
    (F : SpinConfig ι → ℝ) (hUnit : ∀ s ∈ good, |F s| = 1) :
    1 - orderedGibbsBadMass Q hQ good ≤
      ‖euclidAct (witnessLeft F) (orderedGibbsVector Q hQ)‖^2 := by
  classical
  rw [orderedGibbsVector_witness_norm_sq hQ, ← orderedGibbsMass_sum hQ]
  unfold orderedGibbsBadMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : s ∈ good
  · have hsq : F s^2 = 1 := by rw [← sq_abs, hUnit s hs, one_pow]
    simp [hs, hsq]
  · simpa [hs] using mul_nonneg (sq_nonneg (F s)) (orderedGibbsMass_nonneg hQ s)

/-- Rayleigh quotients on nonzero vectors perpendicular to the reference
vector. Real parts agree with the quadratic forms for self-adjoint operators. -/
def orderedRayleighSet {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) (Ω : EuclideanSpace ℂ n) : Set ℝ :=
  {r | ∃ v : EuclideanSpace ℂ n, v ≠ 0 ∧ ⟪Ω,v⟫ = 0 ∧
    (⟪v, euclidAct G v⟫).re / ‖v‖^2 = r}

private theorem orderedRayleighSet_bddBelow {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) (Ω : EuclideanSpace ℂ n) : BddBelow (orderedRayleighSet G Ω) := by
  refine ⟨-‖G‖, ?_⟩
  rintro r ⟨v, hv, _, rfl⟩
  have hp : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hv) 2
  apply (le_div_iff₀ hp).mpr
  have hn : ‖⟪v, euclidAct G v⟫‖ ≤ ‖G‖ * ‖v‖^2 := by
    calc
      _ ≤ ‖v‖ * ‖euclidAct G v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖G‖ * ‖v‖) := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM G]
        exact mul_le_mul_of_nonneg_left ((euclidAct G).le_opNorm v) (norm_nonneg _)
      _ = _ := by ring
  have ha := (Complex.abs_re_le_norm ⟪v, euclidAct G v⟫).trans hn
  simpa only [neg_mul] using (abs_le.mp ha).1

/-- Completing the finite variational argument of §4.1: the Gibbs witness
produces the Rayleigh upper bound with the explicit constant 2 before the site
count. The cut errors and stability are hypotheses, not thermodynamic results. -/
theorem orderedGibbsWitness_global_rayleigh_bound (hQ : Q.IsHermitian)
    (region : ι → Set ι) (good : Set (SpinConfig ι)) (F : SpinConfig ι → ℝ)
    (G T : ι → Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ)
    (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hF : ∀ s, |F s| ≤ 1) (hUnit : ∀ s ∈ good, |F s| = 1)
    (hCenter : (gibbsState Q hQ * Matrix.diagonal (fun s => (F s : ℂ))).trace = 0)
    (hSupport : ∀ i, doubledSupportedIn (region i) (T i))
    (hStable : ∀ i, stableOffRegion (region i) good F)
    (hHerm : ∀ i, (G i).IsHermitian)
    (hNull : ∀ i, euclidAct (G i) (orderedGibbsVector Q hQ) = 0)
    (hCutNorm : ∀ i, ‖T i‖ ≤ M) (hCutError : ∀ i, ‖G i - T i‖ ≤ ε)
    (hp : orderedGibbsBadMass Q hQ good < 1) :
    sInf (orderedRayleighSet (∑ i, G i) (orderedGibbsVector Q hQ)) ≤
      2 * (Fintype.card ι : ℝ) * (M * orderedGibbsBadMass Q hQ good + ε) /
        (1 - orderedGibbsBadMass Q hQ good) := by
  let Ω := orderedGibbsVector Q hQ
  let v := euclidAct (witnessLeft F) Ω
  let p := orderedGibbsBadMass Q hQ good
  let B : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ := ∑ i, G i
  have hden : 1 - p ≤ ‖v‖^2 := orderedGibbsVector_witness_norm_sq_ge hQ good F hUnit
  have hp0 : 0 ≤ p := orderedGibbsBadMass_nonneg hQ good
  have hpos : 0 < 1 - p := sub_pos.mpr hp
  have hv : v ≠ 0 := by
    intro he
    rw [he, norm_zero, zero_pow (by norm_num)] at hden
    exact (not_le_of_gt hpos) hden
  have horth : ⟪Ω,v⟫ = 0 :=
    (orderedGibbsVector_witness_inner_eq_trace hQ F).trans hCenter
  have hnum_site (i : ι) : 2 * (⟪v, euclidAct (G i) v⟫).re ≤ 4 * (M*p + ε) := by
    have hi := orderedWitness_local_variational_bound (region i) good F (G i) (T i) Ω
      hF (hSupport i) (hStable i) (hHerm i) (hNull i) (orderedGibbsVector_norm hQ)
    change 2 * (⟪v, euclidAct (G i) v⟫).re ≤
      4 * ‖T i‖ * ‖euclidAct (witnessBadProjection good) (orderedGibbsVector Q hQ)‖^2 +
        4 * ‖G i - T i‖ at hi
    rw [orderedGibbsVector_badProjection_norm_sq] at hi
    have hcross := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCutNorm i)
      (by norm_num : (0 : ℝ) ≤ 4)) hp0
    have herr := mul_le_mul_of_nonneg_left (hCutError i) (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hnum : (⟪v, euclidAct B v⟫).re ≤ 2 * (Fintype.card ι : ℝ) * (M*p + ε) := by
    have hs := Finset.sum_le_sum (fun i _ => hnum_site i) (s := Finset.univ)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    dsimp only [B]
    rw [map_sum, sum_apply, inner_sum, Complex.re_sum]
    linarith
  have hchosen : (⟪v, euclidAct B v⟫).re / ‖v‖^2 ∈ orderedRayleighSet B Ω :=
    ⟨v, hv, horth, rfl⟩
  change sInf (orderedRayleighSet B Ω) ≤ _
  calc
    _ ≤ (⟪v, euclidAct B v⟫).re / ‖v‖^2 :=
      csInf_le (orderedRayleighSet_bddBelow B Ω) hchosen
    _ ≤ _ / ‖v‖^2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hpos hden

end TFIMCKG
