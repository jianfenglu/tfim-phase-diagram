module
public import TFIMCKG.ExteriorHeatGibbsSource
public import TFIMCKG.ExteriorLocalEquilibriumPhysical
public import TFIMCKG.ExteriorFilteredObsNorm

/-! The first estimate of Lemma 5.4 before the final scalar choice of
spatial and heat clocks. The source is the exact normalized Gibbs-amplitude
source, with its true stationary expectation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem exterior_gibbs_source_hermitian {Q X : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hX : X.IsHermitian) : (gibbsSourceScreen Q X).IsHermitian := by
  change (gibbsSourceScreen Q X)ᴴ=gibbsSourceScreen Q X
  rw [gibbsSourceScreen_eq_bohr hQ,bohrMultiplier_conjTranspose,hX.eq]
  congr 1
  funext w
  simp only [Complex.star_def,Complex.conj_ofReal]
  congr 1
  by_cases h : w=0
  · simp [h]
  · unfold gibbsSourceScalar
    rw [ite_eq_right h,ite_eq_right (neg_ne_zero.mpr h),neg_div,Real.tanh_neg,neg_div_neg_eq]

theorem exterior_commuting_orbit_trace (Q X R : Matrix n n ℂ) (h : Commute R Q) (t : ℝ) :
    (heisenbergTime Q X t*R).trace=(X*R).trace := by
  let a := Complex.I*(t:ℂ)
  let b := -Complex.I*(t:ℂ)
  let L := NormedSpace.exp (a • Q)
  let W := NormedSpace.exp (b • Q)
  have hW : Commute W R := ((h.smul_right b).exp_right).symm
  have hWL : W*L=1 := by
    unfold W L
    rw [←exterior_exp_smul_add]
    have h : b+a=0 := by unfold a b;ring
    rw [h,zero_smul,NormedSpace.exp_zero]
  change (L*X*W*R).trace=(X*R).trace
  calc
    _ = ((L*X)*(W*R)).trace := by rw [mul_assoc]
    _ = ((W*R)*(L*X)).trace := Matrix.trace_mul_comm _ _
    _ = (R*X).trace := by rw [hW.eq,←mul_assoc (R*W),mul_assoc R W L,hWL,mul_one]
    _ = _ := Matrix.trace_mul_comm _ _

theorem exterior_gibbs_source_stationary_trace {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (X : Matrix n n ℂ) :
    (gibbsSourceScreen Q X*(gibbsDensity Q hQ).matrix).trace.re =
      (X*(gibbsDensity Q hQ).matrix).trace.re := by
  let σ := (gibbsDensity Q hQ).matrix
  let T := exteriorTraceAgainst σ
  have hσ : Commute σ Q := by
    change Commute ((partitionFunction Q)⁻¹ • gibbsWeight Q) Q
    apply Commute.smul_left
    unfold gibbsWeight
    exact ((Commute.refl Q).neg_left).exp_left
  have h := exterior_test_gibbs_source_of_history hQ T X 0 0 Real.pi
    (by norm_num) (by norm_num) Real.pi_pos.le (by linarith only [Real.pi_pos])
    (fun t=>by
      rw [exteriorTraceAgainst_apply,sub_mul,Matrix.trace_sub,exterior_commuting_orbit_trace Q X σ hσ]
      simp)
  rw [exteriorTraceAgainst_apply,sub_mul,Matrix.trace_sub,Complex.sub_re,mul_zero,add_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

set_option maxHeartbeats 1200000 in
theorem exterior_tfim_compressed_screen_bound (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g : ℝ)
    (X : SpinCutMatrix (Site L)) (hXH : X.IsHermitian) (hX : X ∈ spinCutAlgebra (B:Set _))
    (hXn : ‖X‖≤1) (f η ζ t : ℝ) (hf : 0≤f) (hη : 0<η) (hη₁ : η≤1)
    (hζ : 0<ζ) (hζ₁ : ζ≤1) (ht : 0<t) (left : Bool) :
    let Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    let p := exteriorTFIMRegionalProposal L B
    let σ := (gibbsDensity Q hQ).matrix
    let c := (σ*X).trace.re
    let E := exteriorRegisterReindex (spinRegisterSplit B)
    let hQ' := physicalEmbedding_hermitian E.toStarAlgHom hQ
    let C := Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)
    let A := Real.exp (exteriorClockLocalExponent K g*(exteriorClockSize B.card ζ)^2)
    let P := exteriorDoubledHeatEuclidean hQ p t
    let U := exteriorMultiplier left (gibbsSourceScreen Q X-(c:ℂ) • 1)
    exteriorTiltTestEnvelope (E Q) hQ' (E X) f →
    ‖P.comp (U.comp P)‖ ≤ f+Real.sqrt (2*η)+Real.sqrt (2*C)*Real.sqrt (Real.sqrt (1/(Real.exp 1*t)))+
      (ζ+(2*sechExpMoment Real.pi)^2*Real.sqrt (2*(A*Real.sqrt (1/(Real.exp 1*t))))) := by
  intro Q hQ p σ c E hQ' C A P U hTilt
  let M := 1/(Real.exp 1*t)
  let D := f+Real.sqrt (2*η)+Real.sqrt (2*C)*Real.sqrt (Real.sqrt M)
  let D' := ζ+(2*sechExpMoment Real.pi)^2*Real.sqrt (2*(A*Real.sqrt M))
  have hp (i : B×Fin 3) : (p i).IsHermitian := pauliProposals_isHermitian L _
  have hn (i : B×Fin 3) : ‖p i‖≤1 := norm_pauliProposals_spectral_le ..
  have hP : P.toLinearMap.IsSymmetric := exteriorDoubledHeatEuclidean_symmetric hQ p hp hn t
  let S := gibbsSourceScreen Q X
  have hσ : (σ*S).trace.re=c := by
    rw [Matrix.trace_mul_comm σ S,exterior_gibbs_source_stationary_trace hQ X]
    exact congrArg Complex.re (Matrix.trace_mul_comm X σ)
  have hc : IsSelfAdjoint (c:ℂ) := by change star (c:ℂ)=(c:ℂ); simp
  have hU : U.toLinearMap.IsSymmetric :=
    exteriorMultiplier_symmetric left ((exterior_gibbs_source_hermitian hQ hXH).sub
      (Matrix.isHermitian_one.smul hc))
  let F := P.comp (U.comp P)
  have hF : F.toLinearMap.IsSymmetric := by
    intro x y
    change inner ℂ (P (U (P x))) y=inner ℂ x (P (U (P y)))
    change ∀ a b, inner ℂ (P a) b=inner ℂ a (P b) at hP
    change ∀ a b, inner ℂ (U a) b=inner ℂ a (U b) at hU
    rw [hP (U (P x)) y,hU (P x) (P y),hP x (U (P y))]
  refine exterior_symmetric_norm_le_of_unit_form F hF (D+D') (by unfold D D' M; positivity) ?_
  intro z hz
  obtain ⟨Z,rfl⟩ := (gaussianVectorizeEquiv (SpinConfig (Site L))).surjective z
  have hZ : cutHSNorm Z^2≤1 := by rw [cutHSNorm_sq,←gaussianVectorize_norm_sq,hz,one_pow]
  let Y := NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) Z
  let w := cutHSNorm Y^2
  let R := if left then Y*Yᴴ else Yᴴ*Y
  have hh : P (gaussianVectorizeEquiv _ Z)=gaussianVectorizeEquiv _ Y :=
    exteriorDoubledHeatEuclidean_apply hQ p t Z
  have hForm := exterior_centered_sandwich_quadratic left P hP S σ Z Y hh
  dsimp only at hForm
  rw [hσ] at hForm
  change (inner ℂ (gaussianVectorizeEquiv _ Z) (F (gaussianVectorizeEquiv _ Z))).re=((R-(w:ℂ) • σ)*S).trace.re at hForm
  rw [hForm]
  have hΔ : |((S-X)*R).trace.re|≤D' := by
    have h := exterior_tfim_heat_gibbs_screen_trace L B b K g t ht X Z hZ hX hXn ζ hζ hζ₁
    cases left
    · exact h.2
    · exact h.1
  have hsplit : ((R-(w:ℂ) • σ)*S).trace.re =
      ((R-(w:ℂ) • σ)*X).trace.re+((S-X)*R).trace.re := by
    rw [Matrix.trace_mul_comm (S-X) R]
    simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,
      Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    unfold c at hσ
    rw [hσ]
    ring
  have hR : R.PosSemidef := by
    cases left
    · exact Matrix.posSemidef_conjTranspose_mul_self Y
    · exact Matrix.posSemidef_self_mul_conjTranspose Y
  have ht2 : (Yᴴ*Y).trace=(w:ℂ) := by
    rw [trace_conjTranspose_mul_eq_gaussianHSNormSq]
    change (gaussianHSNormSq Y:ℂ)=((cutHSNorm Y^2:ℝ):ℂ)
    rw [cutHSNorm_sq]
  have ht1 : (Y*Yᴴ).trace=(w:ℂ) := (Matrix.trace_mul_comm Y Yᴴ).trans ht2
  have htr : R.trace=(w:ℂ) := by
    cases left
    · exact ht2
    · exact ht1
  have hw : 0≤w := sq_nonneg _
  have hw₁ : w≤1 := (exterior_parent_heat_hs_contraction hQ p hp hn t ht.le Z).trans hZ
  have hcap : gaussianParentForm Q p Y≤1/(2*Real.exp 1*t) :=
    (exterior_parent_energy_cap hQ p hp hn t ht Z).trans (div_le_div_of_nonneg_right hZ (by positivity))
  have hab := exterior_gaussian_both_absolute_energies hQ p hp Y
  have hm : 0≤M := by unfold M;positivity
  have hB : 2*(1/(2*Real.exp 1*t))=M := by unfold M;ring
  have hEr : gaussianParentForm Q p (CFC.sqrt R)≤M := by
    cases left
    · have h := gaussianParentForm_nonneg Q p (CFC.sqrt (Y*Yᴴ))
      change gaussianParentForm Q p (CFC.sqrt (Yᴴ*Y))≤M
      linarith only [hcap,hab,hB,h]
    · have h := gaussianParentForm_nonneg Q p (CFC.sqrt (Yᴴ*Y))
      change gaussianParentForm Q p (CFC.sqrt (Y*Yᴴ))≤M
      linarith only [hcap,hab,hB,h]
  have hnear : |((R-(w:ℂ) • σ)*X).trace.re|≤D := by
    apply exterior_unnormalized_positive_test hQ p hp R X hR w hw hw₁ htr f η C M hf hη.le
      (Real.exp_nonneg _) hm hEr
    intro ρ hρ hρt
    exact exterior_tfim_local_test_original L B b K g ρ X hρ hρt hXn f η hη hη₁ hTilt
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hnear hΔ)

end TFIMCKG
