module

public import TFIMCKG.GaussianDiagonalIntegrability

/-! Hilbert–Schmidt Gram expansion for the literal two-ended Gaussian gradient. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator
namespace TFIMCKG

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The action of the pointwise Gram operator for a two-ended gradient. -/
def gaussianTwoEndedGram (L R Y : Matrix n n ℂ) : Matrix n n ℂ :=
  Lᴴ * L * Y + Y * R * Rᴴ - Lᴴ * Y * R - L * Y * Rᴴ

omit [DecidableEq n] in
/-- Exact unnormalized Hilbert–Schmidt expansion, including both mixed
terms with their adjoints in the correct order. -/
theorem gaussianHSNormSq_twoEnded_eq_gram (L R Y : Matrix n n ℂ) :
    gaussianHSNormSq (L * Y - Y * R) =
      (Yᴴ * gaussianTwoEndedGram L R Y).trace.re := by
  rw [← Complex.ofReal_re (gaussianHSNormSq _),
    ← trace_conjTranspose_mul_eq_gaussianHSNormSq]
  simp only [gaussianTwoEndedGram, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
  have h1 : (Rᴴ * Yᴴ * (L * Y)).trace = (Yᴴ * (L * Y * Rᴴ)).trace := by
    rw [mul_assoc Rᴴ Yᴴ (L * Y), Matrix.trace_mul_comm Rᴴ]
    simp only [mul_assoc]
  have h2 : (Rᴴ * Yᴴ * (Y * R)).trace = (Yᴴ * (Y * R * Rᴴ)).trace := by
    rw [mul_assoc Rᴴ Yᴴ (Y * R), Matrix.trace_mul_comm Rᴴ]
    simp only [mul_assoc]
  rw [h1, h2]
  simp only [mul_assoc]
  abel_nf

/-- The actual two-ended Gram operator before time or frequency integration. -/
def gaussianParentGram (Q S Y : Matrix n n ℂ) (v z : ℝ) : Matrix n n ℂ :=
  gaussianTwoEndedGram (heisenbergTime Q (gaussianJump Q S z) v)
    (heisenbergTime Q (gaussianRightEndpoint Q S z) v) Y

def gaussianGramIntegrable {V : Type*} [NormedAddCommGroup V] (f : ℝ → V) : Prop := Integrable f

private def gaussianGramPairCLM (Y : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (((Matrix.traceLinearMap n ℂ ℂ).comp
    (LinearMap.mulLeft ℂ Yᴴ)).toContinuousLinearMap.restrictScalars ℝ)

private theorem gaussianGramPairCLM_apply (Y A : Matrix n n ℂ) :
    gaussianGramPairCLM Y A = (Yᴴ * A).trace.re := rfl

/-- Move the Hilbert–Schmidt pairing through the two exact Bochner
integrals. The hypotheses concern genuine integrability of the
operator-valued Gram, not an operator identity. -/
theorem gaussianParentProposalForm_eq_integrated_gram (Q S Y : Matrix n n ℂ)
    (hz : ∀ v : ℝ, gaussianGramIntegrable (fun z : ℝ =>
      gaussianWeight z • gaussianParentGram Q S Y v z))
    (hv : gaussianGramIntegrable (fun v : ℝ => gaussianParentTimeWeight v •
      (∫ z : ℝ, gaussianWeight z • gaussianParentGram Q S Y v z))) :
    gaussianParentProposalForm Q S Y =
      (Yᴴ * (∫ v : ℝ, gaussianParentTimeWeight v •
        (∫ z : ℝ, gaussianWeight z • gaussianParentGram Q S Y v z))).trace.re := by
  let T := gaussianGramPairCLM Y
  change (∫ v : ℝ, gaussianParentTimeWeight v *
    ∫ z : ℝ, gaussianParentGradientDensity Q S Y v z) =
      T (∫ v : ℝ, gaussianParentTimeWeight v •
        (∫ z : ℝ, gaussianWeight z • gaussianParentGram Q S Y v z))
  let F (v : ℝ) := gaussianParentTimeWeight v •
    (∫ z : ℝ, gaussianWeight z • gaussianParentGram Q S Y v z)
  change _ = T (∫ v : ℝ, F v)
  have hcomm : (∫ v : ℝ, T (F v)) = T (∫ v : ℝ, F v) :=
    T.integral_comp_comm (φ := F) hv
  rw [← hcomm]
  apply integral_congr_ae
  filter_upwards with v
  dsimp only [F]
  simp only [map_smul, smul_eq_mul]
  congr 1
  let G (z : ℝ) := gaussianWeight z • gaussianParentGram Q S Y v z
  change _ = T (∫ z : ℝ, G z)
  have hcomm' : (∫ z : ℝ, T (G z)) = T (∫ z : ℝ, G z) :=
    T.integral_comp_comm (φ := G) (hz v)
  rw [← hcomm']
  apply integral_congr_ae
  filter_upwards with z
  simp only [G, map_smul, smul_eq_mul, gaussianParentGradientDensity]
  congr 1
  exact gaussianHSNormSq_twoEnded_eq_gram _ _ _

private theorem integral_CLM_pair_sub_sub {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (U T : V →L[ℝ] V) (d e f g : ℝ → V)
    (hd : Integrable d) (he : Integrable e) (hf : Integrable f) (hg : Integrable g) :
    (∫ z : ℝ, U (d z) + T (e z) - f z - g z) =
      U (∫ z : ℝ, d z) + T (∫ z : ℝ, e z) - (∫ z : ℝ, f z) - ∫ z : ℝ, g z := by
  let d' (z : ℝ) := U (d z)
  let e' (z : ℝ) := T (e z)
  have hd' : Integrable d' := U.integrable_comp hd
  have he' : Integrable e' := T.integrable_comp he
  calc
    _ = (∫ z : ℝ, d' z + e' z - f z) - ∫ z : ℝ, g z :=
      integral_sub ((hd'.add he').sub hf) hg
    _ = ((∫ z : ℝ, d' z + e' z) - ∫ z : ℝ, f z) - ∫ z : ℝ, g z := by
      congr 1
      exact integral_sub (hd'.add he') hf
    _ = ((∫ z : ℝ, d' z) + (∫ z : ℝ, e' z) - ∫ z : ℝ, f z) - ∫ z : ℝ, g z := by
      congr 2
      exact integral_add hd' he'
    _ = _ := by
      have hDc : (∫ z : ℝ, d' z) = U (∫ z : ℝ, d z) := U.integral_comp_comm (φ := d) hd
      have hEc : (∫ z : ℝ, e' z) = T (∫ z : ℝ, e z) := T.integral_comp_comm (φ := e) he
      rw [hDc, hEc]

/-- Exact single-proposal parent identity as soon as the four concrete
diagonal integrability obligations are supplied. -/
theorem gaussianParentProposalForm_eq_neg_generator_of_integrable [Nonempty n]
    {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian) (hS : S.IsHermitian) (A : Matrix n n ℂ)
    (hloss :
      let L (v z : ℝ) := heisenbergTime Q (gaussianJump Q S z) v
      let R (v z : ℝ) := heisenbergTime Q (gaussianRightEndpoint Q S z) v
      let D (v z : ℝ) := gaussianWeight z • ((L v z)ᴴ * L v z)
      let E (v z : ℝ) := gaussianWeight z • (R v z * (R v z)ᴴ)
      (∀ v, gaussianBochnerIntegrable (D v)) ∧
      (∀ v, gaussianBochnerIntegrable (E v)) ∧
      gaussianBochnerIntegrable (fun v : ℝ => gaussianParentTimeWeight v • ∫ z : ℝ, D v z) ∧
      gaussianBochnerIntegrable (fun v : ℝ => gaussianParentTimeWeight v • ∫ z : ℝ, E v z)) :
    let Y := kmsSandwich Q hQ A
    gaussianParentProposalForm Q S Y =
      (Yᴴ * (-(gaussianDoubledGenerator hQ (fun _ : Unit => S) Y))).trace.re := by
  intro Y
  let L (v z : ℝ) := heisenbergTime Q (gaussianJump Q S z) v
  let R (v z : ℝ) := heisenbergTime Q (gaussianRightEndpoint Q S z) v
  let D (v z : ℝ) := gaussianWeight z • ((L v z)ᴴ * L v z)
  let E (v z : ℝ) := gaussianWeight z • (R v z * (R v z)ᴴ)
  let F (v z : ℝ) := gaussianWeight z • ((L v z)ᴴ * Y * R v z)
  let G (v z : ℝ) := gaussianWeight z • (L v z * Y * (R v z)ᴴ)
  let UL : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (LinearMap.mulRight ℝ Y).toContinuousLinearMap
  let UR : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (LinearMap.mulLeft ℝ Y).toContinuousLinearMap
  have hdecomp (v z : ℝ) : gaussianWeight z • gaussianParentGram Q S Y v z =
      UL (D v z) + UR (E v z) - F v z - G v z := by
    change gaussianWeight z • gaussianTwoEndedGram (L v z) (R v z) Y =
      (D v z) * Y + Y * (E v z) - F v z - G v z
    simp only [gaussianTwoEndedGram, smul_sub, smul_add, D, E, F, G, Matrix.smul_mul,
      Matrix.mul_smul, mul_assoc]
  obtain ⟨hD, hE, hDv, hEv⟩ := hloss
  obtain ⟨hF, hG, hFv, hGv⟩ := gaussianParent_mixed_integrable hQ hS Y
  have hinner (v : ℝ) :
      (∫ z : ℝ, gaussianWeight z • gaussianParentGram Q S Y v z) =
        UL (∫ z : ℝ, D v z) + UR (∫ z : ℝ, E v z) - (∫ z : ℝ, F v z) - (∫ z : ℝ, G v z) := by
    simp_rw [hdecomp]
    exact integral_CLM_pair_sub_sub UL UR (D v) (E v) (F v) (G v)
      (hD v) (hE v) (hF v) (hG v)
  have hz (v : ℝ) : gaussianGramIntegrable (fun z : ℝ =>
      gaussianWeight z • gaussianParentGram Q S Y v z) := by
    unfold gaussianGramIntegrable
    simp_rw [hdecomp]
    exact (((UL.integrable_comp (hD v)).add (UR.integrable_comp (hE v))).sub (hF v)).sub (hG v)
  let d (v : ℝ) := gaussianParentTimeWeight v • ∫ z : ℝ, D v z
  let e (v : ℝ) := gaussianParentTimeWeight v • ∫ z : ℝ, E v z
  let f (v : ℝ) := gaussianParentTimeWeight v • ∫ z : ℝ, F v z
  let g (v : ℝ) := gaussianParentTimeWeight v • ∫ z : ℝ, G v z
  have houter (v : ℝ) :
      gaussianParentTimeWeight v • (∫ z : ℝ, gaussianWeight z • gaussianParentGram Q S Y v z) =
        UL (d v) + UR (e v) - f v - g v := by
    rw [hinner]
    simp only [d, e, f, g, smul_sub, smul_add, map_smul]
  have hd := UL.integrable_comp (show gaussianBochnerIntegrable d from hDv)
  have he := UR.integrable_comp (show gaussianBochnerIntegrable e from hEv)
  have hf : gaussianBochnerIntegrable f := hFv
  have hg : gaussianBochnerIntegrable g := hGv
  have hv : gaussianGramIntegrable (fun v : ℝ => gaussianParentTimeWeight v •
      ∫ z : ℝ, gaussianWeight z • gaussianParentGram Q S Y v z) := by
    unfold gaussianGramIntegrable
    simp_rw [houter]
    exact (((hd.add he).sub hf).sub hg)
  rw [gaussianParentProposalForm_eq_integrated_gram Q S Y hz hv]
  have hmatrix : (∫ v : ℝ, gaussianParentTimeWeight v •
      (∫ z : ℝ, gaussianWeight z • gaussianParentGram Q S Y v z)) =
      UL (∫ v : ℝ, d v) + UR (∫ v : ℝ, e v) - ((∫ v : ℝ, f v) + (∫ v : ℝ, g v)) := by
    simp_rw [houter]
    calc
      _ = UL (∫ v : ℝ, d v) + UR (∫ v : ℝ, e v) -
          (∫ v : ℝ, f v) - ∫ v : ℝ, g v :=
        integral_CLM_pair_sub_sub UL UR d e f g hDv hEv hf hg
      _ = _ := by abel_nf
  rw [hmatrix, neg_gaussianDoubledGenerator_eq_losses_sub_gain hQ _ (fun _ => hS) A]
  let M := (∫ v : ℝ, gaussianParentTimeWeight v •
    heisenbergTime Q (gaussianRateOperator Q (fun _ : Unit => S)) v)
  have hM := gaussianParent_integrated_diagonal_losses hQ (fun _ : Unit => S) (fun _ => hS)
  have hMd : (∫ v : ℝ, d v) = M := by
    simpa only [Fintype.sum_unique, d, D, L, M] using hM.1
  have hMe : (∫ v : ℝ, e v) = M := by
    simpa only [Fintype.sum_unique, e, E, R, M] using hM.2
  have hGain : (∫ v : ℝ, f v) + (∫ v : ℝ, g v) =
      kmsSandwich Q hQ (gaussianObservableGain Q (fun _ : Unit => S) A) := by
    simpa only [f, g, F, G, L, R, gaussianObservableGain, Fintype.sum_unique] using
      gaussianParent_integrated_mixed_gain hQ hS A
  rw [hMd, hMe, hGain]
  rfl

/-- Exact two-ended gradient representation of the single-proposal
negative doubled Gibbs generator (the local form in §4.1). -/
theorem gaussianParentProposalForm_eq_neg_generator [Nonempty n]
    {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian) (hS : S.IsHermitian) (A : Matrix n n ℂ) :
    let Y := kmsSandwich Q hQ A
    gaussianParentProposalForm Q S Y =
      (Yᴴ * (-(gaussianDoubledGenerator hQ (fun _ : Unit => S) Y))).trace.re :=
  gaussianParentProposalForm_eq_neg_generator_of_integrable hQ hS A
    (gaussianParent_diagonal_integrable hQ hS)

theorem bohrMultiplier_sum_input {ι : Type*} [Fintype ι]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (f : ℝ → ℂ)
    (p : ι → Matrix n n ℂ) :
    bohrMultiplier hQ f (∑ a, p a) = ∑ a, bohrMultiplier hQ f (p a) := by
  simp only [bohrMultiplier, Matrix.mul_sum, Matrix.sum_mul]
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  have hentry : Matrix.of (fun i j =>
      f (hQ.eigenvalues i - hQ.eigenvalues j) * (∑ a, Uᴴ * p a * U) i j) =
      ∑ a, Matrix.of (fun i j => f (hQ.eigenvalues i - hQ.eigenvalues j) * (Uᴴ * p a * U) i j) := by
    ext i j
    simp [Matrix.sum_apply, Finset.mul_sum]
  change U * (Matrix.of _) * Uᴴ = _
  rw [hentry, Matrix.mul_sum, Matrix.sum_mul]

theorem gaussianHeisenberg_eq_sum_proposals {ι : Type*} [Fintype ι]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    gaussianHeisenberg hQ p A = ∑ a, gaussianHeisenberg hQ (fun _ : Unit => p a) A := by
  simp only [gaussianHeisenberg, gaussianCoherent, gaussianRateOperator, Fintype.sum_unique,
    bohrMultiplier_sum_input hQ, Finset.smul_sum, Matrix.sum_mul, Matrix.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- Exact two-ended gradient representation for the full finite Gaussian
CKG parent, for every Hilbert–Schmidt vector and every finite Hermitian
proposal family. This is an identity with the original generator, with
no integrability, locality, or phase assumption as a premise. -/
theorem gaussianParentForm_eq_neg_doubledGenerator {ι : Type*} [Fintype ι] [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) (Y : Matrix n n ℂ) :
    gaussianParentForm Q p Y =
      (Yᴴ * (-(gaussianDoubledGenerator hQ p Y))).trace.re := by
  let A := (kmsSandwichEquiv Q hQ).symm Y
  have hY : Y = kmsSandwich Q hQ A := by
    rw [← kmsSandwichEquiv_apply]
    exact ((kmsSandwichEquiv Q hQ).apply_symm_apply Y).symm
  rw [hY]
  generalize hW : kmsSandwich Q hQ A = W
  have hsum : gaussianDoubledGenerator hQ p W =
      ∑ a, gaussianDoubledGenerator hQ (fun _ : Unit => p a) W := by
    rw [← hW, gaussianDoubledGenerator_kmsSandwich hQ p hp]
    simp_rw [gaussianDoubledGenerator_kmsSandwich hQ _ (fun _ => hp _)]
    rw [gaussianHeisenberg_eq_sum_proposals]
    simp only [← kmsSandwichEquiv_apply, map_sum]
  have heq (a : ι) : gaussianParentProposalForm Q (p a) W =
      (Wᴴ * (-(gaussianDoubledGenerator hQ (fun _ : Unit => p a) W))).trace.re := by
    rw [← hW]
    exact gaussianParentProposalForm_eq_neg_generator hQ (hp a) A
  simp_rw [gaussianParentForm, heq, hsum, ← Finset.sum_neg_distrib, Matrix.mul_sum,
    Matrix.trace_sum, Complex.re_sum]

end TFIMCKG
