module

public import TFIMCKG.TraceMixing

/-! Exact attainment of the finite-volume KMS gap and the corresponding
trace mixing obstruction from manuscript §4.2. -/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators Matrix ComplexOrder
namespace TFIMCKG

private theorem exact_finite_symmetric_gap {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
    (T : V →ₗ[ℂ] V) (hT : T.IsSymmetric) (u : V) (hu : T u = 0)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ x : V, inner ℂ u x = 0 → ε * ‖x‖ ^ 2 ≤ -(inner ℂ x (T x)).re)
    (hx : ∃ x : V, x ≠ 0 ∧ inner ℂ u x = 0) :
    ∃ δ > (0 : ℝ),
      Module.End.HasEigenvalue T ((-δ : ℝ) : ℂ) ∧
      (∀ x : V, inner ℂ u x = 0 → δ * ‖x‖ ^ 2 ≤ -(inner ℂ x (T x)).re) ∧
      (∀ c : ℝ, (∀ x : V, inner ℂ u x = 0 → c * ‖x‖ ^ 2 ≤ -(inner ℂ x (T x)).re) → c ≤ δ) := by
  classical
  let N := Module.finrank ℂ V
  let B := hT.eigenvectorBasis (rfl : Module.finrank ℂ V = N)
  let e := hT.eigenvalues (rfl : Module.finrank ℂ V = N)
  have hB (i : Fin N) : T (B i) = (e i : ℂ) • B i := hT.apply_eigenvectorBasis rfl i
  have horth (i : Fin N) (hi : e i ≠ 0) : inner ℂ u (B i) = 0 := by
    have hh := hT u (B i)
    rw [hu, hB, inner_zero_left, inner_smul_right] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.ofReal_ne_zero.mpr hi)
  have he (i : Fin N) (hi : e i ≠ 0) (c : ℝ)
      (hc : ∀ x : V, inner ℂ u x = 0 → c * ‖x‖ ^ 2 ≤ -(inner ℂ x (T x)).re) :
      c ≤ -e i := by
    have hh := hc (B i) (horth i hi)
    rw [hB, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul] at hh
    norm_num [B.orthonormal.norm_eq_one i] at hh
    exact hh
  let I := {i : Fin N // e i ≠ 0}
  have ins : Nonempty I := by
    by_contra! hnone
    obtain ⟨x, hx0, hxo⟩ := hx
    have hTx : T x = 0 := by
      nth_rw 1 [← B.sum_repr' x]
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have h0 : e i = 0 := by
        by_contra hh
        exact hnone.false ⟨i, hh⟩
      simp [map_smul, hB, h0]
    have h := hbound x hxo
    rw [hTx, inner_zero_right, Complex.zero_re, neg_zero] at h
    exact (not_lt_of_ge h) (mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hx0)))
  let : Nonempty I := ins
  obtain ⟨j, hj⟩ := Finite.exists_min fun i : I => -e i
  have hj0 := j.property
  have heig := hT.hasEigenvalue_eigenvalues (rfl : Module.finrank ℂ V = N) (j : Fin N)
  refine ⟨-e j, hε.trans_le (he j hj0 _ hbound), by simpa [e] using heig, ?_, ?_⟩
  · intro x hxo
    have hcoeff0 (i : Fin N) (hi : e i = 0) : inner ℂ (B i) x = 0 := by
      have hnull : T (B i) = 0 := by simp [hB, hi]
      have hc := hbound (B i - (inner ℂ u (B i) / inner ℂ u u) • u) (by
        by_cases hu0 : u = 0
        · simp [hu0]
        · simp only [inner_sub_right, inner_smul_right]
          rw [div_mul_cancel₀ _ (inner_self_ne_zero.mpr hu0), sub_self])
      have hTzero : T (B i - (inner ℂ u (B i) / inner ℂ u u) • u) = 0 := by
        simp [hu, hnull]
      rw [hTzero, inner_zero_right, Complex.zero_re, neg_zero] at hc
      have hh : B i - (inner ℂ u (B i) / inner ℂ u u) • u = 0 := by
        by_contra hn
        exact (not_lt_of_ge hc) (mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hn)))
      rw [sub_eq_zero.mp hh, inner_smul_left, hxo, mul_zero]
    have hterm (i : Fin N) :
        (inner ℂ x (B i) * inner ℂ (B i) (T x)).re =
          e i * ‖inner ℂ (B i) x‖ ^ 2 := by
      rw [← hT (B i) x, hB i, inner_smul_left, starRingEnd_apply,
        Complex.star_def, Complex.conj_ofReal]
      change (inner ℂ x (B i) * ((e i : ℂ) * inner ℂ (B i) x)).re = _
      rw [mul_left_comm, Complex.re_ofReal_mul]
      have hRe : (inner ℂ x (B i) * inner ℂ (B i) x).re =
          ‖inner ℂ x (B i) * inner ℂ (B i) x‖ :=
        inner_mul_symm_re_eq_norm (𝕜 := ℂ) x (B i)
      rw [hRe, norm_mul, norm_inner_symm x, pow_two]
    rw [← B.sum_sq_norm_inner_right x, Finset.mul_sum,
      ← B.sum_inner_mul_inner x (T x), Complex.re_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [hterm, ← neg_mul]
    by_cases hi : e i = 0
    · simp [hcoeff0 i hi]
    · exact mul_le_mul_of_nonneg_right (hj ⟨i, hi⟩) (sq_nonneg _)
  · intro c hc
    exact he j hj0 c hc

/-- On a nonempty spatial box, the optimal Rayleigh gap is attained at an
actual negative eigenvalue of the literal Gaussian generator. -/
theorem tfimGaussianVectorGenerator_exact_gap (L : ℕ) (b : Boundary) (K g : ℝ)
    (hL : 0 < L) :
    ∃ δ > (0 : ℝ),
      Module.End.HasEigenvalue (tfimGaussianVectorGenerator L b K g) ((-δ : ℝ) : ℂ) ∧
      (∀ x, inner ℂ (tfimGaussianGibbsVector L b K g) x = 0 →
        δ * ‖x‖ ^ 2 ≤ -(inner ℂ x (tfimGaussianVectorGenerator L b K g x)).re) ∧
      (∀ c : ℝ, (∀ x, inner ℂ (tfimGaussianGibbsVector L b K g) x = 0 →
        c * ‖x‖ ^ 2 ≤ -(inner ℂ x (tfimGaussianVectorGenerator L b K g x)).re) → c ≤ δ) := by
  classical
  obtain ⟨ε, hε, hε'⟩ := tfimGaussianVectorGenerator_finite_gap L b K g
  refine exact_finite_symmetric_gap _
    (gaussianVectorGenerator_isSymmetric _ _ (pauliProposals_isHermitian L))
    (tfimGaussianGibbsVector L b K g) ?_ ε hε hε' ?_
  · unfold tfimGaussianGibbsVector
    rw [gaussianVectorGenerator_vec, gaussianDoubledGenerator_gibbsSqrt _ _ (pauliProposals_isHermitian L),
      map_zero]
  · let n := SpinConfig (Site L)
    let z : n := fun _ => true
    let w : n := fun _ => false
    have hzw : z ≠ w := by
      intro h
      have h' := congrFun h (⟨0, hL⟩, ⟨0, hL⟩)
      simp [z, w] at h'
    let A : Matrix n n ℂ := Matrix.single z w 1
    let F := gaussianStateWeightEquiv _ (hamiltonian_isHermitian L b K g)
    have hA : A ≠ 0 := by
      intro hz
      have hh := congrFun (congrFun hz z) w
      simp [A] at hh
    refine ⟨F A, ?_, ?_⟩
    · intro h
      exact hA (F.injective (h.trans (map_zero F).symm))
    · unfold tfimGaussianGibbsVector
      rw [inner_gibbs_gaussianStateWeightEquiv]
      exact Matrix.trace_single_eq_of_ne z w (1 : ℂ) hzw


/-- KMS gap as the least positive rate in the doubled spectrum. Its defining
set is nonempty on a positive-side square or torus. -/
noncomputable def tfimGaussianKMSGap (L : ℕ) (b : Boundary) (K g : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue
    (tfimGaussianVectorGenerator L b K g) ((-r : ℝ) : ℂ)}

/-- The nontrivial finite-box spectral gap is positive, attained, and is the
optimal lower bound for the centered Rayleigh quotient. -/
theorem tfimGaussianKMSGap_characterization (L : ℕ) (b : Boundary) (K g : ℝ)
    (hL : 0 < L) :
    0 < tfimGaussianKMSGap L b K g ∧
    Module.End.HasEigenvalue (tfimGaussianVectorGenerator L b K g)
      ((-(tfimGaussianKMSGap L b K g) : ℝ) : ℂ) ∧
    (∀ x, inner ℂ (tfimGaussianGibbsVector L b K g) x = 0 →
      tfimGaussianKMSGap L b K g * ‖x‖ ^ 2 ≤
      -(inner ℂ x (tfimGaussianVectorGenerator L b K g x)).re) ∧
    (∀ c : ℝ, (∀ x, inner ℂ (tfimGaussianGibbsVector L b K g) x = 0 →
      c * ‖x‖ ^ 2 ≤ -(inner ℂ x (tfimGaussianVectorGenerator L b K g x)).re) →
      c ≤ tfimGaussianKMSGap L b K g) := by
  obtain ⟨δ, hδ, hEig, hbound, hopt⟩ := tfimGaussianVectorGenerator_exact_gap L b K g hL
  let T := tfimGaussianVectorGenerator L b K g
  let u := tfimGaussianGibbsVector L b K g
  have hsym : T.IsSymmetric :=
    gaussianVectorGenerator_isSymmetric _ _ (pauliProposals_isHermitian L)
  have hu : T u = 0 := by
    change gaussianVectorGenerator _ (pauliProposals L) (gaussianVectorizeEquiv _
      (gibbsSqrt _ (hamiltonian_isHermitian L b K g))) = 0
    rw [gaussianVectorGenerator_vec, gaussianDoubledGenerator_gibbsSqrt _ _ (pauliProposals_isHermitian L),
      map_zero]
  have hleast : IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue T ((-r : ℝ) : ℂ)} δ := by
    refine ⟨⟨hδ, hEig⟩, ?_⟩
    rintro c ⟨hc, hce⟩
    obtain ⟨x, hx, hx0⟩ := hce.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hx
    have horth : inner ℂ u x = 0 := by
      have hh := hsym u x
      rw [hu, hx, inner_zero_left, inner_smul_right] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hc.ne'))
    have h := hbound x horth
    change δ * ‖x‖ ^ 2 ≤ -(inner ℂ x (T x)).re at h
    rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul] at h
    have hR : ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    change δ * ‖x‖ ^ 2 ≤ -(-c * ((‖x‖ : ℂ) ^ 2).re) at h
    rw [hR, neg_mul, neg_neg] at h
    have hh : δ * ‖x‖^2 ≤ c * ‖x‖^2 := h
    exact le_of_mul_le_mul_right hh (sq_pos_of_pos (norm_pos_iff.mpr hx0))
  rw [show tfimGaussianKMSGap L b K g = δ from hleast.csInf_eq]
  exact ⟨hδ, hEig, hbound, hopt⟩


/-- Exact slow-mode trace mixing obstruction at the canonical KMS gap,
for both finite spatial boundary carriers. -/
theorem tfimGaussianStateEvolution_half_trace_lower_at_gap
    (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L) :
    ∃ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ t : ℝ, 0 ≤ t →
        Real.exp (-(tfimGaussianKMSGap L b K g * t)) / 2 ≤ matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ -
            gibbsState _ (hamiltonian_isHermitian L b K g)) / 2 := by
  obtain ⟨hδ, hEig, _, _⟩ := tfimGaussianKMSGap_characterization L b K g hL
  exact tfimGaussianStateEvolution_half_trace_lower_of_vector_eigenvalue
    L b K g _ hδ hEig

/-- Pointwise form of `t_mix(1/4) ≥ log 2 / λ` from §4.2; it does not
assign an infimum convention when no threshold time exists. -/
theorem tfimGaussianStateEvolution_log_two_div_gap_le_of_half_trace_le_quarter
    (L : ℕ) (b : Boundary) (K g t : ℝ) (hL : 0 < L) (ht : 0 ≤ t)
    (hmix : ∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      ρ.PosSemidef → ρ.trace = 1 → matrixTraceNorm
        (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ -
          gibbsState _ (hamiltonian_isHermitian L b K g)) / 2 ≤ 1 / 4) :
    Real.log 2 / tfimGaussianKMSGap L b K g ≤ t := by
  obtain ⟨hδ, hEig, _, _⟩ := tfimGaussianKMSGap_characterization L b K g hL
  exact tfimGaussianStateEvolution_log_two_div_le_of_half_trace_le_quarter
    L b K g _ t hδ ht hEig hmix

end TFIMCKG

