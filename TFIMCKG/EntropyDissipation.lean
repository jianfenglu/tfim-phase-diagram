module

public import TFIMCKG.EntropyProduction
public import TFIMCKG.EntropyKlein
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The faithful-state entropy chain rule and the Grönwall step in §2.3. -/

@[expose] public noncomputable section

namespace TFIMCKG

open Filter Set
open scoped Topology Matrix Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix logarithm is continuous on its faithful (positive definite) domain. -/
theorem continuousOn_cfc_log_posDef :
    ContinuousOn (fun A : Matrix n n ℂ => cfc Real.log A) {A | A.PosDef} := by
  refine ContinuousOn.cfc_of_mem_nhdsSet (s := Ioi (0 : ℝ)) Real.log
    (a := fun A : Matrix n n ℂ => A) ?_ continuous_id.continuousOn ?_ ?_
  · apply isOpen_Ioi.mem_nhdsSet.mpr
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨A, hA, hx⟩ := hx
    change A.PosDef at hA
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hA.eigenvalues_pos i
  · exact fun A hA => (show A.PosDef from hA).isHermitian.isSelfAdjoint
  · exact fun x hx => (Real.continuousAt_log (ne_of_gt hx)).continuousWithinAt

/-- The faithful-state Bregman identity for Umegaki entropy relative to a fixed state. -/
theorem umegakiEntropy_sub_eq_trace_add (ρ τ σ : FaithfulDensityMatrix n) :
    umegakiEntropy ρ σ - umegakiEntropy τ σ =
      ((ρ.matrix - τ.matrix) *
        (matrixLog τ.matrix τ.posDef - matrixLog σ.matrix σ.posDef)).trace.re +
        umegakiEntropy ρ τ := by
  simp only [umegakiEntropy, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  ring

/-- Differentiating entropy along a faithful differentiable state path, without assuming
commuting matrices or differentiability of the matrix logarithm. Klein's inequality
sandwiches the difference quotient between the two endpoint trace pairings. -/
theorem hasDerivWithinAt_umegakiEntropy {ρ : ℝ → FaithfulDensityMatrix n}
    {σ : FaithfulDensityMatrix n} {s : Set ℝ} {t : ℝ}
    {V : Matrix n n ℂ}
    (hρ : HasDerivWithinAt (fun x => (ρ x).matrix) V s t) :
    HasDerivWithinAt (fun x => umegakiEntropy (ρ x) σ)
      ((V * (matrixLog (ρ t).matrix (ρ t).posDef -
        matrixLog σ.matrix σ.posDef)).trace.re) s t := by
  let f : ℝ → Matrix n n ℂ := fun x => (ρ x).matrix
  let l : ℝ → Matrix n n ℂ := fun x =>
    matrixLog (ρ x).matrix (ρ x).posDef - matrixLog σ.matrix σ.posDef
  let A : ℝ → ℝ := fun x => (slope f t x * l t).trace.re
  let B : ℝ → ℝ := fun x => (slope f t x * l x).trace.re
  have hD : Tendsto (slope f t) (𝓝[s \ {t}] t) (𝓝 V) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hρ
  have hl : ContinuousWithinAt l s t := by
    apply ContinuousWithinAt.sub _ continuousWithinAt_const
    change ContinuousWithinAt (fun x : ℝ => cfc Real.log (f x)) s t
    exact (continuousOn_cfc_log_posDef (f t) (ρ t).posDef).comp (f := f)
      hρ.continuousWithinAt (fun x _ => (ρ x).posDef)
  have hlt : Tendsto l (𝓝[s \ {t}] t) (𝓝 (l t)) :=
    hl.tendsto.mono_left (nhdsWithin_mono t sdiff_subset)
  have htr : Continuous (fun M : Matrix n n ℂ => M.trace) := by
    simp only [Matrix.trace, Matrix.diag]
    fun_prop
  have hA : Tendsto A (𝓝[s \ {t}] t) (𝓝 ((V * l t).trace.re)) := by
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (htr.continuousAt.tendsto.comp (hD.mul tendsto_const_nhds))
  have hB : Tendsto B (𝓝[s \ {t}] t) (𝓝 ((V * l t).trace.re)) := by
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (htr.continuousAt.tendsto.comp (hD.mul hlt))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hmin : Tendsto (fun x => min (A x) (B x)) (𝓝[s \ {t}] t) (𝓝 ((V * l t).trace.re)) := by simpa using hA.min hB
  have hmax : Tendsto (fun x => max (A x) (B x)) (𝓝[s \ {t}] t) (𝓝 ((V * l t).trace.re)) := by simpa using hA.max hB
  have hbounds (x : ℝ) :
      min (A x) (B x) ≤ slope (fun y => umegakiEntropy (ρ y) σ) t x ∧
        slope (fun y => umegakiEntropy (ρ y) σ) t x ≤ max (A x) (B x) := by
    have h₁ : (((ρ x).matrix - (ρ t).matrix) * l t).trace.re ≤
        umegakiEntropy (ρ x) σ - umegakiEntropy (ρ t) σ := by
      rw [umegakiEntropy_sub_eq_trace_add]
      exact le_add_of_nonneg_right (umegakiEntropy_nonneg _ _)
    have h₂ : umegakiEntropy (ρ x) σ - umegakiEntropy (ρ t) σ ≤
        (((ρ x).matrix - (ρ t).matrix) * l x).trace.re := by
      have h := umegakiEntropy_sub_eq_trace_add (ρ t) (ρ x) σ
      change _ = (((ρ t).matrix - (ρ x).matrix) * l x).trace.re + _ at h
      rw [← neg_sub (ρ x).matrix (ρ t).matrix, neg_mul, Matrix.trace_neg, Complex.neg_re] at h
      linarith [umegakiEntropy_nonneg (ρ t) (ρ x)]
    have hscale (M : Matrix n n ℂ) :
        (slope f t x * M).trace.re =
          (x - t)⁻¹ * (((ρ x).matrix - (ρ t).matrix) * M).trace.re := by
      dsimp only [f]
      rw [slope_def_module, smul_mul_assoc, Matrix.trace_smul, Complex.real_smul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hAx : A x = (x - t)⁻¹ * (((ρ x).matrix - (ρ t).matrix) * l t).trace.re :=
      hscale (l t)
    have hBx : B x = (x - t)⁻¹ * (((ρ x).matrix - (ρ t).matrix) * l x).trace.re :=
      hscale (l x)
    rw [hAx, hBx, slope_def_module, smul_eq_mul]
    by_cases h : 0 ≤ (x - t)⁻¹
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h₁ h),
        (mul_le_mul_of_nonneg_left h₂ h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h₂ (le_of_not_ge h)),
        (mul_le_mul_of_nonpos_left h₁ (le_of_not_ge h)).trans (le_max_left _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    (Eventually.of_forall fun x => (hbounds x).1)
    (Eventually.of_forall fun x => (hbounds x).2)

/-- A spectral floor of the reference state bounds the initial entropy, with natural
logarithms. No commutation of the trial state and reference is required. -/
theorem umegakiEntropy_le_neg_log_of_eigenvalues_ge (ρ σ : FaithfulDensityMatrix n)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ j, m ≤ σ.posDef.isHermitian.eigenvalues j) :
    umegakiEntropy ρ σ ≤ -Real.log m := by
  let p := ρ.posDef.isHermitian
  let q := σ.posDef.isHermitian
  let x := p.eigenvalues
  let y := q.eigenvalues
  let w := eigenbasisOverlap p q
  have hn (i j : n) : 0 ≤ w i j := sq_nonneg _
  have hxpos (i : n) : 0 < x i := ρ.posDef.eigenvalues_pos i
  have hsum : (∑ i, x i) = 1 := by
    have h := congrArg Complex.re p.trace_eq_sum_eigenvalues
    simpa [x, ρ.trace_one, Complex.re_sum] using h.symm
  have hx (i : n) : x i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => (hxpos j).le) (Finset.mem_univ i)
  have hlog : ContinuousOn Real.log (spectrum ℝ ρ.matrix) := by
    intro t ht
    rw [p.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    exact (Real.continuousAt_log (hxpos i).ne').continuousWithinAt
  have hself := trace_cfc_mul_eq_sum_overlap p q (fun t => t * Real.log t) (1 : ℝ → ℝ)
  rw [cfc_mul (fun t : ℝ => t) _ _ continuous_id.continuousOn hlog,
    cfc_id' ℝ ρ.matrix p.isSelfAdjoint,
    cfc_one (R := ℝ) (a := σ.matrix) (ha := q.isSelfAdjoint), mul_one] at hself
  have hself' : (ρ.matrix * matrixLog ρ.matrix ρ.posDef).trace.re ≤ 0 := by
    change (ρ.matrix * cfc Real.log ρ.matrix).trace.re ≤ 0
    rw [hself]
    simp only [Pi.one_apply, mul_one]
    exact Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hxpos i).le (Real.log_nonpos (hxpos i).le (hx i)))
        (hn i j)
  have href := trace_cfc_mul_eq_sum_overlap p q (fun t => t) Real.log
  rw [cfc_id' ℝ ρ.matrix p.isSelfAdjoint] at href
  have htotal := trace_cfc_mul_eq_sum_overlap p q (fun t => t) (1 : ℝ → ℝ)
  rw [cfc_id' ℝ ρ.matrix p.isSelfAdjoint,
    cfc_one (R := ℝ) (a := σ.matrix) (ha := q.isSelfAdjoint),
    mul_one, ρ.trace_one, Complex.one_re] at htotal
  simp only [Pi.one_apply, mul_one] at htotal
  have href' : Real.log m ≤ (ρ.matrix * matrixLog σ.matrix σ.posDef).trace.re := by
    change Real.log m ≤ (ρ.matrix * cfc Real.log σ.matrix).trace.re
    rw [href]
    calc
      Real.log m = ∑ i, ∑ j, (x i * Real.log m) * w i j := by
        conv_lhs => rw [← one_mul (Real.log m), htotal]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.log_le_log hm (hfloor j)) (hxpos i).le) (hn i j)
  simp only [umegakiEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

private theorem cfc_exp_eq_weight {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) :
    cfc Real.exp (-Q) = gibbsWeight Q := by
  let A := -Q
  let hA := hQ.neg
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let u := Unitary.toUnits hA.eigenvectorUnitary
  have hdiag : A = (u : Matrix n n ℂ) * D * (↑u⁻¹ : Matrix n n ℂ) :=
    hA.spectral_theorem
  change cfc Real.exp A = NormedSpace.exp A
  conv_rhs => rw [hdiag, Matrix.exp_units_conj u D]
  rw [hA.cfc_eq Real.exp, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  dsimp only [D]
  rw [Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  change (u : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ)) *
    (↑u⁻¹ : Matrix n n ℂ) = _
  simp only [Complex.ofReal_exp]

variable [Nonempty n]

/-- The initial faithful entropy cost in §2.3 is at most the log matrix dimension
plus twice the operator norm of the dimensionless Hamiltonian. -/
theorem umegakiEntropy_gibbsDensity_le_log_card_add_two_norm
    (ρ : FaithfulDensityMatrix n) (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    umegakiEntropy ρ (gibbsDensity Q hQ) ≤ Real.log (Fintype.card n : ℝ) + 2 * ‖Q‖ := by
  let d : ℝ := Fintype.card n
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast Fintype.card_pos
  let Z := partitionFunction Q
  have hZ : 0 < Z := partitionFunction_pos Q hQ
  let A := -Q
  let hA := hQ.neg
  let a := hA.eigenvalues
  let v : Matrix n n ℂ := hA.eigenvectorUnitary
  have hbound {x : ℝ} (hx : x ∈ spectrum ℝ A) : |x| ≤ ‖Q‖ := by
    simpa only [Real.norm_eq_abs, A, norm_neg] using spectrum.norm_le_norm_of_mem hx
  have htrace : Z = ∑ i, Real.exp (a i) := by
    change (gibbsWeight Q).trace.re = _
    rw [← cfc_exp_eq_weight hQ, hA.cfc_eq Real.exp, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply]
    change (v * Matrix.diagonal (fun i => (Real.exp (a i) : ℂ)) * vᴴ).trace.re = _
    have hv : vᴴ * v = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [Matrix.trace_mul_comm, ← mul_assoc, hv, one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hZb : Z ≤ d * Real.exp ‖Q‖ := by
    rw [htrace]
    calc
      _ ≤ ∑ _i : n, Real.exp ‖Q‖ := Finset.sum_le_sum fun i _ =>
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hbound (hA.eigenvalues_mem_spectrum_real i)))
      _ = _ := by simp [d]
  have hstate : gibbsState Q hQ = cfc (fun x : ℝ => Z⁻¹ * Real.exp x) A := by
    rw [cfc_const_mul _ _ _ Real.continuous_exp.continuousOn, cfc_exp_eq_weight hQ]
    rfl
  let m := Real.exp (-‖Q‖) / (d * Real.exp ‖Q‖)
  have hm : 0 < m := div_pos (Real.exp_pos _) (mul_pos hd (Real.exp_pos _))
  have hfloor (j : n) : m ≤ (gibbsDensity Q hQ).posDef.isHermitian.eigenvalues j := by
    let x := (gibbsDensity Q hQ).posDef.isHermitian.eigenvalues j
    have hx : x ∈ spectrum ℝ (gibbsState Q hQ) :=
      (gibbsDensity Q hQ).posDef.isHermitian.eigenvalues_mem_spectrum_real j
    have haspec := cfc_map_spectrum (fun z : ℝ => Z⁻¹ * Real.exp z) A hA.isSelfAdjoint
      (continuous_const.mul Real.continuous_exp).continuousOn
    rw [hstate, haspec] at hx
    obtain ⟨k, hk, hkx⟩ := hx
    change m ≤ x
    rw [← hkx]
    change m ≤ Z⁻¹ * Real.exp k
    rw [mul_comm, ← div_eq_mul_inv]
    have hk' : -‖Q‖ ≤ k := by
      have h := (neg_abs_le k).trans' (neg_le_neg (hbound hk))
      exact h
    apply div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hk') hZ hZb
  refine (umegakiEntropy_le_neg_log_of_eigenvalues_ge ρ (gibbsDensity Q hQ) hm hfloor).trans ?_
  change -Real.log (Real.exp (-‖Q‖) / (d * Real.exp ‖Q‖)) ≤ _
  rw [Real.log_div (Real.exp_ne_zero _) (mul_ne_zero hd.ne' (Real.exp_ne_zero _)),
    Real.log_mul hd.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  change _ ≤ Real.log d + 2 * ‖Q‖
  linarith

variable {ι : Type*} [Fintype ι]

/-- Along any faithful solution of the exact Gaussian CKG evolution, the derivative
of relative entropy is the negative of the Gaussian entropy production. -/
theorem hasDerivWithinAt_umegakiEntropy_gaussian {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) {ρ : ℝ → FaithfulDensityMatrix n} {s : Set ℝ} {t : ℝ}
    (hρ : HasDerivWithinAt (fun x => (ρ x).matrix) (gaussianGenerator hQ p (ρ t).matrix) s t) :
    HasDerivWithinAt (fun x => umegakiEntropy (ρ x) (gibbsDensity Q hQ))
      (-gaussianEntropyProduction hQ p (ρ t)) s t := by
  simpa only [gaussianEntropyProduction, neg_neg, gibbsDensity]
    using hasDerivWithinAt_umegakiEntropy hρ (σ := gibbsDensity Q hQ)

/-- The faithful-state Grönwall step of §2.3 for trajectories of the exact CKG
generator. The MLSI premise is pointwise over all faithful states. -/
theorem gaussian_umegakiEntropy_exp_decay {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) {ρ : ℝ → FaithfulDensityMatrix n} {α : ℝ}
    (hMLSI : ∀ η : FaithfulDensityMatrix n,
      α * umegakiEntropy η (gibbsDensity Q hQ) ≤ gaussianEntropyProduction hQ p η)
    (hρ : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (fun y => (ρ y).matrix)
      (gaussianGenerator hQ p (ρ x).matrix) (Ici 0) x)
    {t : ℝ} (ht : 0 ≤ t) :
    umegakiEntropy (ρ t) (gibbsDensity Q hQ) ≤
      Real.exp (-α * t) * umegakiEntropy (ρ 0) (gibbsDensity Q hQ) := by
  let D : ℝ → ℝ := fun x => umegakiEntropy (ρ x) (gibbsDensity Q hQ)
  let G : ℝ → ℝ := fun x => Real.exp (α * x) * D x
  have hD (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : HasDerivWithinAt D
      (-gaussianEntropyProduction hQ p (ρ x)) (Ici 0) x :=
    hasDerivWithinAt_umegakiEntropy_gaussian hQ p (hρ x hx)
  have hG (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : HasDerivWithinAt G
      (Real.exp (α * x) * (α * D x - gaussianEntropyProduction hQ p (ρ x))) (Ici 0) x := by
    have he : HasDerivAt (fun y : ℝ => Real.exp (α * y)) (Real.exp (α * x) * α) x := by
      have hm : HasDerivAt (fun y : ℝ => α * y) α x := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul α
      exact (Real.hasDerivAt_exp (α * x)).comp x hm
    convert he.hasDerivWithinAt.mul (hD x hx) using 1
    ring
  have ha : AntitoneOn G (Ici (0 : ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x hx => (hG x hx).continuousWithinAt)
      (f' := fun x => Real.exp (α * x) *
        (α * D x - gaussianEntropyProduction hQ p (ρ x)))
    · exact fun x hx => (hG x (interior_subset hx)).mono interior_subset
    · intro x hx
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hMLSI (ρ x)))
  have hGt := ha (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  change Real.exp (α * t) * D t ≤ Real.exp (α * 0) * D 0 at hGt
  simpa [← mul_assoc, ← Real.exp_add] using
    (mul_le_mul_of_nonneg_left hGt (Real.exp_nonneg (-α * t)))

end TFIMCKG
