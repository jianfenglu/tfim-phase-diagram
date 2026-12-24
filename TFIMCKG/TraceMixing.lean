module

public import TFIMCKG.GaussianFiniteGap
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Finite-dimensional exponential dynamics for the literal CKG generator,
and its convergence in Gibbs-weighted Hilbert–Schmidt coordinates. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped InnerProductSpace BigOperators Matrix ComplexOrder

private theorem endExp_apply_of_eigenvector {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (T : V →L[ℂ] V) (v : V) (z : ℂ)
    (hv : T v = z • v) : NormedSpace.exp T v = Complex.exp z • v := by
  have hp (k : ℕ) : (T ^ k) v = z ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul,
        pow_succ]
  let ev := ContinuousLinearMap.apply ℂ V v
  change ev (NormedSpace.exp T) = _
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) T,
    ev.map_tsum (NormedSpace.expSeries_summable' T)]
  simp only [map_smul, ContinuousLinearMap.apply_apply, hp, smul_smul, ev]
  let sc := ContinuousLinearMap.toSpanSingleton ℂ v
  change (∑' k : ℕ, sc ((k.factorial : ℂ)⁻¹ • z ^ k)) = _
  rw [← sc.map_tsum (NormedSpace.expSeries_summable' z)]
  rw [← congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) z, Complex.exp_eq_exp_ℂ]
  rfl

/-- The exact finite-dimensional time evolution, defined by the Banach-algebra
exponential of the literal doubled generator. -/
def tfimGaussianVectorEvolution (L : ℕ) (b : Boundary) (K g t : ℝ) :
    EuclideanSpace ℂ (SpinConfig (Site L) × SpinConfig (Site L)) →L[ℂ]
      EuclideanSpace ℂ (SpinConfig (Site L) × SpinConfig (Site L)) :=
  NormedSpace.exp ((t : ℂ) • (tfimGaussianVectorGenerator L b K g).toContinuousLinearMap)

private theorem symmetric_exp_norm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
    (T : V →ₗ[ℂ] V) (hT : T.IsSymmetric) (u v : V) (hu : T u = 0)
    (hv : inner ℂ u v = 0) (δ t : ℝ) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hgap : ∀ x : V, inner ℂ u x = 0 → δ * ‖x‖^2 ≤ -(inner ℂ x (T x)).re) :
    ‖NormedSpace.exp ((t : ℂ) • T.toContinuousLinearMap) v‖ ≤
      Real.exp (-(δ * t)) * ‖v‖ := by
  classical
  let N := Module.finrank ℂ V
  let B := hT.eigenvectorBasis (rfl : Module.finrank ℂ V = N)
  let e := hT.eigenvalues (rfl : Module.finrank ℂ V = N)
  let F : V →L[ℂ] V := NormedSpace.exp ((t : ℂ) • T.toContinuousLinearMap)
  have hB (i : Fin N) : T (B i) = (e i : ℂ) • B i := hT.apply_eigenvectorBasis rfl i
  have hF (i : Fin N) : F (B i) = (Real.exp (t * e i) : ℂ) • B i := by
    change (NormedSpace.exp ((t : ℂ) • T.toContinuousLinearMap)) (B i) = _
    rw [endExp_apply_of_eigenvector _ _ ((t * e i : ℝ) : ℂ), ← Complex.ofReal_exp]
    change (t : ℂ) • T (B i) = ((t * e i : ℝ) : ℂ) • B i
    rw [hB, smul_smul, Complex.ofReal_mul]
  have hco (i : Fin N) : inner ℂ (B i) (F v) =
      (Real.exp (t * e i) : ℂ) * inner ℂ (B i) v := by
    nth_rw 1 [← B.sum_repr' v]
    rw [map_sum, inner_sum]
    simp only [map_smul, hF, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal]
    simp [mul_comm]
  have hcoeff (i : Fin N) :
      ‖inner ℂ (B i) (F v)‖ ^ 2 ≤
        (Real.exp (-(δ * t))) ^ 2 * ‖inner ℂ (B i) v‖ ^ 2 := by
    by_cases hi : e i = 0
    · have hnull : T (B i) = 0 := by simp [hB, hi]
      have hzero : inner ℂ (B i) v = 0 := by
        have hc := hgap (B i - (inner ℂ u (B i) / inner ℂ u u) • u) (by
          by_cases hu0 : u = 0
          · simp [hu0]
          · simp only [inner_sub_right, inner_smul_right]
            rw [div_mul_cancel₀ _ (inner_self_ne_zero.mpr hu0), sub_self])
        have hTzero : T (B i - (inner ℂ u (B i) / inner ℂ u u) • u) = 0 := by
          simp [hu, hnull]
        rw [hTzero, inner_zero_right, Complex.zero_re, neg_zero] at hc
        have hh : B i - (inner ℂ u (B i) / inner ℂ u u) • u = 0 := by
          by_contra hn
          exact (not_lt_of_ge hc) (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hn)))
        rw [sub_eq_zero.mp hh, inner_smul_left, hv, mul_zero]
      simp [hco, hzero]
    · have horth : inner ℂ u (B i) = 0 := by
        have hh := hT u (B i)
        rw [hu, hB, inner_zero_left, inner_smul_right] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.ofReal_ne_zero.mpr hi)
      have hh := hgap (B i) horth
      rw [hB, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul] at hh
      have hnorm : ‖B i‖ = 1 := B.orthonormal.norm_eq_one i
      norm_num [hnorm] at hh
      have hle : Real.exp (t * e i) ≤ Real.exp (-(δ * t)) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (show e i ≤ -δ by linarith) ht])
      rw [hco, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hle _) (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  rw [← B.sum_sq_norm_inner_right (F v), mul_pow, ← B.sum_sq_norm_inner_right v, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hcoeff i)

/-- Any positive finite-volume Rayleigh bound for the exact doubled CKG
generator gives the same decay exponent in Gibbs-centered Hilbert–Schmidt
coordinates, with no factor loss in the gap. -/
theorem tfimGaussianVectorEvolution_norm_le (L : ℕ) (b : Boundary) (K g δ t : ℝ)
    (hδ : 0 < δ) (ht : 0 ≤ t)
    (hgap : ∀ x, inner ℂ (tfimGaussianGibbsVector L b K g) x = 0 →
      δ * ‖x‖^2 ≤ -(inner ℂ x (tfimGaussianVectorGenerator L b K g x)).re)
    (x : EuclideanSpace ℂ (SpinConfig (Site L) × SpinConfig (Site L)))
    (hx : inner ℂ (tfimGaussianGibbsVector L b K g) x = 0) :
    ‖tfimGaussianVectorEvolution L b K g t x‖ ≤ Real.exp (-(δ * t)) * ‖x‖ := by
  apply symmetric_exp_norm_le _ (gaussianVectorGenerator_isSymmetric _ _ (pauliProposals_isHermitian L))
    (tfimGaussianGibbsVector L b K g) x _ hx δ t hδ ht hgap
  unfold tfimGaussianGibbsVector
  rw [gaussianVectorGenerator_vec, gaussianDoubledGenerator_gibbsSqrt _ _ (pauliProposals_isHermitian L),
    map_zero]


private theorem endExp_intertwine {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (T : V →L[ℂ] V) (U : W →L[ℂ] W) (J : V →L[ℂ] W)
    (hJ : ∀ x, J (T x) = U (J x)) (x : V) :
    J (NormedSpace.exp T x) = NormedSpace.exp U (J x) := by
  have hp (k : ℕ) : J ((T ^ k) x) = (U ^ k) (J x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hJ, ih]
  let ev := ContinuousLinearMap.apply ℂ V x
  let ev' := ContinuousLinearMap.apply ℂ W (J x)
  change (J.comp ev) (NormedSpace.exp T) = ev' (NormedSpace.exp U)
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) T,
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) U,
    (J.comp ev).map_tsum (NormedSpace.expSeries_summable' T),
    ev'.map_tsum (NormedSpace.expSeries_summable' U)]
  simp only [map_smul, ContinuousLinearMap.comp_apply, ev, ev',
    ContinuousLinearMap.apply_apply, hp]

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- State-picture passage to Hilbert–Schmidt coordinates is the inverse
Gibbs quarter-root sandwich followed by vectorization. -/
def gaussianStateWeightEquiv (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    Matrix n n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (n × n) :=
  (kmsSandwichEquiv Q hQ).symm.trans (gaussianVectorizeEquiv n)

/-- Ordinary vectorization of the exact Schrödinger-picture generator. -/
def gaussianUnweightedVectorGenerator {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) :
    EuclideanSpace ℂ (n × n) →ₗ[ℂ] EuclideanSpace ℂ (n × n) :=
  let E := gaussianVectorizeEquiv n
  E.toLinearMap.comp ((gaussianGeneratorLinearMap hQ p).comp E.symm.toLinearMap)

/-- The exact exponential evolution on density matrices, using the ordinary
vectorization of the literal Schrödinger-picture generator. -/
def gaussianStateEvolution {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  let E := gaussianVectorizeEquiv n
  let U := NormedSpace.exp ((t : ℂ) • (gaussianUnweightedVectorGenerator hQ p).toContinuousLinearMap)
  E.symm.toLinearMap.comp (U.toLinearMap.comp E.toLinearMap)

/-- State evolution conjugates into the very same doubled dynamics used for the
KMS spectral gap, not the ordinary Hilbert–Schmidt adjoint dynamics. -/
theorem gaussianStateWeightEquiv_evolution {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (t : ℝ) (A : Matrix n n ℂ) :
    gaussianStateWeightEquiv Q hQ (gaussianStateEvolution hQ p t A) =
      NormedSpace.exp ((t : ℂ) • (gaussianVectorGenerator hQ p).toContinuousLinearMap)
        (gaussianStateWeightEquiv Q hQ A) := by
  let F := kmsSandwichEquiv Q hQ
  let E := matrixSandwichEquiv ((gibbsSqrt_posDef Q hQ).isUnit.unit)
  have hE : E = F.trans F := by
    apply LinearEquiv.ext
    intro X
    change E X = F (F X)
    simp only [E, matrixSandwichEquiv_apply, IsUnit.unit_spec, F,
      kmsSandwichEquiv_apply, kmsSandwich]
    rw [← gibbsFourthRoot_mul_self Q hQ]
    simp only [mul_assoc]
  let V := gaussianVectorizeEquiv n
  let J := ((V.symm.trans (gaussianStateWeightEquiv Q hQ)).toLinearMap).toContinuousLinearMap
  have hJW : ∀ x : EuclideanSpace ℂ (n × n),
      J (((t : ℂ) • (gaussianUnweightedVectorGenerator hQ p).toContinuousLinearMap) x)
        = (((t : ℂ) • (gaussianVectorGenerator hQ p).toContinuousLinearMap) (J x)) := by
    intro x
    obtain ⟨X, rfl⟩ := V.surjective x
    change gaussianStateWeightEquiv Q hQ
        (V.symm ((t : ℂ) • V (gaussianGeneratorLinearMap hQ p (V.symm (V X))))) =
      (t : ℂ) • gaussianVectorGenerator hQ p
        (gaussianStateWeightEquiv Q hQ (V.symm (V X)))
    simp only [LinearEquiv.symm_apply_apply, map_smul]
    congr 1
    change gaussianVectorizeEquiv n (F.symm (gaussianGeneratorLinearMap hQ p X)) =
      gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n (F.symm X))
    rw [gaussianVectorGenerator_vec]
    congr 1
    change F.symm (gaussianGeneratorLinearMap hQ p X) =
      F (E.symm (gaussianGeneratorLinearMap hQ p (E (F.symm (F.symm X)))))
    rw [hE]
    simp [F]
  have h := endExp_intertwine _ _ J hJW (V A)
  simpa only [J, V, gaussianStateEvolution, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_coe] using h

/-- Orthogonality to the Gibbs vector in state coordinates means ordinary
zero trace, not Gibbs-weighted trace. -/
theorem inner_gibbs_gaussianStateWeightEquiv (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) :
    inner ℂ (gaussianVectorizeEquiv n (gibbsSqrt Q hQ)) (gaussianStateWeightEquiv Q hQ A) =
      A.trace := by
  let F := kmsSandwichEquiv Q hQ
  obtain ⟨B, rfl⟩ := F.surjective A
  have hB : gaussianStateWeightEquiv Q hQ (F B) = gaussianVectorizeEquiv n B := by
    change gaussianVectorizeEquiv n (F.symm (F B)) = gaussianVectorizeEquiv n B
    rw [LinearEquiv.symm_apply_apply]
  rw [hB, gaussianVectorize_inner, gaussianHSPairing, (gibbsSqrt_posDef Q hQ).isHermitian.eq]
  simp only [F, kmsSandwichEquiv_apply, kmsSandwich]
  rw [← gibbsFourthRoot_mul_self Q hQ]
  exact (Matrix.trace_mul_cycle (gibbsFourthRoot Q hQ) B (gibbsFourthRoot Q hQ)).symm

/-- Exact Gibbs-weighted Hilbert–Schmidt contraction for every traceless
matrix under the literal TFIM state evolution. A Rayleigh lower bound `δ`
is used as a premise; this statement does not assume it is uniform in `L`. -/
theorem tfimGaussianStateEvolution_weighted_norm_le (L : ℕ) (b : Boundary)
    (K g δ t : ℝ) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hgap : ∀ x, inner ℂ (tfimGaussianGibbsVector L b K g) x = 0 →
      δ * ‖x‖^2 ≤ -(inner ℂ x (tfimGaussianVectorGenerator L b K g x)).re)
    (A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) (hA : A.trace = 0) :
    ‖gaussianStateWeightEquiv _ (hamiltonian_isHermitian L b K g)
      (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t A)‖ ≤
      Real.exp (-(δ * t)) *
        ‖gaussianStateWeightEquiv _ (hamiltonian_isHermitian L b K g) A‖ := by
  rw [gaussianStateWeightEquiv_evolution]
  apply tfimGaussianVectorEvolution_norm_le L b K g δ t hδ ht hgap
  rw [tfimGaussianGibbsVector, inner_gibbs_gaussianStateWeightEquiv, hA]

section TraceDuality

open scoped Matrix.Norms.L2Operator

/-- Nuclear/trace norm in its dual characterization: the operator norm of
the linear functional `A ↦ Tr(A B)` for test matrices in the Euclidean
operator norm. The trace here is the ordinary, unnormalized trace. -/
def matrixTraceNorm (B : Matrix n n ℂ) : ℝ :=
  ‖((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ B)).toContinuousLinearMap‖

omit [Nonempty n] in
/-- Hölder trace duality in its one-observable form. -/
theorem norm_trace_mul_le_opNorm_mul_traceNorm (A B : Matrix n n ℂ) :
    ‖(A * B).trace‖ ≤ ‖A‖ * matrixTraceNorm B := by
  rw [mul_comm, matrixTraceNorm]
  exact (((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ B)).toContinuousLinearMap).le_opNorm A

/-- A Hermitian observable attains its operator norm (in absolute
expectation) at a pure state. No faithful-state assumption is used. -/
theorem exists_pure_state_abs_trace_eq_opNorm (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∃ ρ : Matrix n n ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ‖(A * ρ).trace‖ = ‖A‖ := by
  classical
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => |hA.eigenvalues j|)
  let v := hA.eigenvectorBasis i
  let ρ := Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v))
  have hv : (star (WithLp.ofLp v)) ⬝ᵥ WithLp.ofLp v = 1 := by
    have ho : inner ℂ v v = (1 : ℂ) :=
      by rw [inner_self_eq_norm_sq_to_K]; norm_num [v, hA.eigenvectorBasis.orthonormal.norm_eq_one i]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at ho
    exact (dotProduct_comm _ _).trans ho
  refine ⟨ρ, Matrix.posSemidef_vecMulVec_self_star _, ?_, ?_⟩
  · dsimp only [ρ]
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hv]
  · have he : A *ᵥ WithLp.ofLp v = (hA.eigenvalues i : ℂ) • WithLp.ofLp v := by
      have hm := hA.mulVec_eigenvectorBasis i
      change A *ᵥ WithLp.ofLp v = hA.eigenvalues i • WithLp.ofLp v at hm
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hm
      exact hm
    dsimp only [ρ]
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, he, smul_dotProduct,
      dotProduct_comm (WithLp.ofLp v), hv, smul_eq_mul, mul_one]
    conv_rhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply le_antisymm
    · change |hA.eigenvalues i| ≤ ‖Complex.ofReal ∘ hA.eigenvalues‖
      have hh := norm_le_pi_norm (Complex.ofReal ∘ hA.eigenvalues) i
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hh
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      intro j
      simpa [Complex.norm_real, Real.norm_eq_abs] using hi j

end TraceDuality

omit [Nonempty n] in
/-- A real observable eigenmode has exactly exponential expectation under the
literal Schrödinger-picture dynamics on every initial matrix. -/
theorem trace_gaussianStateEvolution_of_observable_eigenvector {ι : Type*}
    [Fintype ι] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ)
    (A ρ : Matrix n n ℂ) (r t : ℝ) (hA : gaussianHeisenberg hQ p A = (r : ℂ) • A) :
    (A * gaussianStateEvolution hQ p t ρ).trace =
      (Real.exp (t * r) : ℂ) * (A * ρ).trace := by
  let V := gaussianVectorizeEquiv n
  let J : EuclideanSpace ℂ (n × n) →L[ℂ] ℂ :=
    ((Matrix.traceLinearMap n ℂ ℂ).comp
      ((LinearMap.mulLeft ℂ A).comp V.symm.toLinearMap)).toContinuousLinearMap
  let T := (t : ℂ) • (gaussianUnweightedVectorGenerator hQ p).toContinuousLinearMap
  let W := ContinuousLinearMap.toSpanSingleton ℂ ((t * r : ℝ) : ℂ)
  have hJ (x : EuclideanSpace ℂ (n × n)) : J (T x) = W (J x) := by
    obtain ⟨X, rfl⟩ := V.surjective x
    change
      (A * V.symm ((t : ℂ) • V (gaussianGeneratorLinearMap hQ p
        (V.symm (V X))))).trace =
      (A * V.symm (V X)).trace • ((t * r : ℝ) : ℂ)
    simp only [LinearEquiv.symm_apply_apply, map_smul,
      show gaussianGeneratorLinearMap hQ p X = gaussianGenerator hQ p X from rfl,
      Matrix.mul_smul, Matrix.trace_smul, trace_mul_gaussianGenerator, hA,
      Matrix.smul_mul, smul_eq_mul, Complex.ofReal_mul]
    ring
  have he := endExp_intertwine T W J hJ (V ρ)
  rw [endExp_apply_of_eigenvector W _ ((t * r : ℝ) : ℂ)
    (by change J (V ρ) * ((t * r : ℝ) : ℂ) = _; simp [mul_comm])] at he
  rw [← Complex.ofReal_exp] at he
  change (A * gaussianStateEvolution hQ p t ρ).trace =
    (Real.exp (t * r) : ℂ) * (A * V.symm (V ρ)).trace at he
  simpa only [LinearEquiv.symm_apply_apply] using he

section SlowMode

open scoped Matrix.Norms.L2Operator

/-- The half-trace lower bound in manuscript §4.2, for any nonzero
Hermitian negative-eigenvalue observable. Centering follows from
stationarity and is not an extra premise. The initial state is chosen
before time and works for every time simultaneously. -/
theorem gaussianStateEvolution_half_trace_lower_of_observable_eigenvector {ι : Type*}
    [Fintype ι] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (A : Matrix n n ℂ) (hHerm : A.IsHermitian) (hA0 : A ≠ 0)
    (δ : ℝ) (hδ : 0 < δ)
    (hA : gaussianHeisenberg hQ p A = ((-δ : ℝ) : ℂ) • A) :
    ∃ ρ : Matrix n n ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ t : ℝ, 0 ≤ t →
        Real.exp (-(δ * t)) / 2 ≤
          matrixTraceNorm (gaussianStateEvolution hQ p t ρ - gibbsState Q hQ) / 2 := by
  have hcenter : (A * gibbsState Q hQ).trace = 0 := by
    have h := trace_mul_gaussianGenerator hQ p A (gibbsState Q hQ)
    rw [gaussianGenerator_gibbsState_eq_zero hQ p hp, hA, mul_zero,
      Matrix.trace_zero, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hδ.ne'))
  obtain ⟨ρ, hρ, htrace, htest⟩ := exists_pure_state_abs_trace_eq_opNorm A hHerm
  refine ⟨ρ, hρ, htrace, fun t _ => ?_⟩
  have hpair := norm_trace_mul_le_opNorm_mul_traceNorm A
    (gaussianStateEvolution hQ p t ρ - gibbsState Q hQ)
  rw [mul_sub, Matrix.trace_sub, hcenter, sub_zero,
    trace_gaussianStateEvolution_of_observable_eigenvector hQ p A ρ (-δ) t hA,
    norm_mul, htest, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hpair
  have hnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [show -(δ * t) = t * (-δ) by ring]
  exact le_of_mul_le_mul_right (by simpa only [mul_comm] using hpair) hnorm


theorem exists_hermitian_observable_of_vector_eigenvalue {ι : Type*} [Fintype ι]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ)
    (hp : ∀ a, (p a).IsHermitian) (r : ℝ)
    (he : Module.End.HasEigenvalue (gaussianVectorGenerator hQ p) (r : ℂ)) :
    ∃ A : Matrix n n ℂ, A.IsHermitian ∧ A ≠ 0 ∧ gaussianHeisenberg hQ p A = (r : ℂ) • A := by
  obtain ⟨x, hx, hx0⟩ := he.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hx
  let E := (kmsSandwichEquiv Q hQ).trans (gaussianVectorizeEquiv n)
  obtain ⟨A, rfl⟩ := E.surjective x
  have hA0 : A ≠ 0 := by
    intro hz
    exact hx0 (by simp [hz])
  have hA : gaussianHeisenberg hQ p A = (r : ℂ) • A := by
    apply E.injective
    rw [map_smul, ← hx]
    change gaussianVectorizeEquiv n (kmsSandwichEquiv Q hQ (gaussianHeisenberg hQ p A)) =
      gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n (kmsSandwichEquiv Q hQ A))
    rw [gaussianVectorGenerator_vec, kmsSandwichEquiv_apply, kmsSandwichEquiv_apply,
      gaussianDoubledGenerator_kmsSandwich hQ p hp]
  have hAdj : gaussianHeisenberg hQ p Aᴴ = (r : ℂ) • Aᴴ := by
    rw [← gaussianHeisenberg_conjTranspose hQ p, hA, Matrix.conjTranspose_smul]
    simp
  let T := gaussianHeisenbergLinearMap hQ p
  have hT (D : Matrix n n ℂ) : T D = gaussianHeisenberg hQ p D :=
    gaussianHeisenbergLinearMap_apply hQ p hp D
  by_cases hadd : A + Aᴴ = 0
  · let B := Complex.I • (A - Aᴴ)
    have hb0 : B ≠ 0 := by
      intro hz
      obtain he | he := smul_eq_zero.mp hz
      · exact Complex.I_ne_zero he
      · have he' := sub_eq_zero.mp he
        rw [← he', ← two_smul ℂ A] at hadd
        exact hA0 ((smul_eq_zero.mp hadd).resolve_left (by norm_num))
    refine ⟨B, ?_, hb0, ?_⟩
    · unfold Matrix.IsHermitian
      simp only [B, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul]
      rw [← smul_neg, neg_sub]
    · rw [← hT]
      dsimp only [B]
      rw [map_smul, map_sub, hT, hT, hA, hAdj, ← smul_sub, smul_comm]
  · refine ⟨A + Aᴴ, ?_, hadd, ?_⟩
    · change (A + Aᴴ)ᴴ = A + Aᴴ
      simp [add_comm]
    · rw [← hT, map_add, hT, hT, hA, hAdj, smul_add]

/-- Literal Gaussian CKG slow-mode lower bound stated directly using the
real doubled spectral eigenvalue. This applies in particular to the KMS
gap eigenvalue whenever the centered subspace is nontrivial. -/
theorem tfimGaussianStateEvolution_half_trace_lower_of_vector_eigenvalue
    (L : ℕ) (b : Boundary) (K g δ : ℝ) (hδ : 0 < δ)
    (he : Module.End.HasEigenvalue (tfimGaussianVectorGenerator L b K g) ((-δ : ℝ) : ℂ)) :
    ∃ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ t : ℝ, 0 ≤ t →
        Real.exp (-(δ * t)) / 2 ≤ matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ -
            gibbsState _ (hamiltonian_isHermitian L b K g)) / 2 := by
  obtain ⟨A, hAH, hA0, hA⟩ := exists_hermitian_observable_of_vector_eigenvalue
    (hamiltonian_isHermitian L b K g) (pauliProposals L) (pauliProposals_isHermitian L)
    (-δ) he
  exact gaussianStateEvolution_half_trace_lower_of_observable_eigenvector
    (hamiltonian_isHermitian L b K g) (pauliProposals L) (pauliProposals_isHermitian L)
    A hAH hA0 δ hδ hA

/-- Any nonnegative time at which the worst-case half trace distance is
at most `1/4` is at least `log 2 / δ` for each doubled eigenvalue `-δ < 0`.
This formulation avoids an empty-set convention for a mixing-time infimum. -/
theorem tfimGaussianStateEvolution_log_two_div_le_of_half_trace_le_quarter
    (L : ℕ) (b : Boundary) (K g δ t : ℝ) (hδ : 0 < δ) (ht : 0 ≤ t)
    (he : Module.End.HasEigenvalue (tfimGaussianVectorGenerator L b K g) ((-δ : ℝ) : ℂ))
    (hmix : ∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      ρ.PosSemidef → ρ.trace = 1 → matrixTraceNorm
        (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ -
          gibbsState _ (hamiltonian_isHermitian L b K g)) / 2 ≤ 1 / 4) :
    Real.log 2 / δ ≤ t := by
  obtain ⟨ρ, hρ, htr, hslow⟩ :=
    tfimGaussianStateEvolution_half_trace_lower_of_vector_eigenvalue L b K g δ hδ he
  have hbound : Real.exp (-(δ * t)) ≤ (2 : ℝ)⁻¹ := by
    have h := (hslow t ht).trans (hmix ρ hρ htr)
    linarith
  have hlog := Real.strictMonoOn_log.monotoneOn (Real.exp_pos _ : Real.exp (-(δ * t)) ∈ Set.Ioi (0 : ℝ))
    (by change (0 : ℝ) < (2 : ℝ)⁻¹; positivity) hbound
  rw [Real.log_exp, Real.log_inv] at hlog
  apply (div_le_iff₀ hδ).2
  nlinarith

end SlowMode

end TFIMCKG
