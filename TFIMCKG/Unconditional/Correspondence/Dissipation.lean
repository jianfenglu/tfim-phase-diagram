module

public import TFIMCKG.Unconditional.Correspondence.Optimal
public import TFIMCKG.EntropyFlowNativeClosedDecay

/-!
# Ordinary entropy production and contraction

The derivative at zero is taken from nonnegative times. Entropy production
is tested on faithful inputs. The equivalent contraction uses all states,
including the boundary of the density matrices.
-/

public section
namespace TFIMCKG
open Set Filter
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- The complex trace formula holds also for singular input. The function
used in the first term takes the value zero at a zero eigenvalue. -/
theorem ofReal_exteriorEntropyClosed {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (σ : FaithfulDensityMatrix n) :
    (exteriorEntropyClosed A σ : ℂ) =
      (cfc (fun x : ℝ => x * Real.log x) A - A * cfc Real.log σ.matrix).trace := by
  have h : (cfc (fun x : ℝ => x * Real.log x) A).IsHermitian := cfc_predicate _ _
  have hs : (cfc Real.log σ.matrix).IsHermitian := matrixLog_isHermitian _ σ.posDef
  unfold exteriorEntropyClosed matrixLog
  apply Complex.conj_eq_iff_re.mp
  change star (cfc _ A - A * cfc Real.log σ.matrix).trace = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    h.eq, hA.isHermitian.eq, hs.eq, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm]

/-- Relative entropy is continuous on the entire positive cone. -/
theorem continuousOn_exteriorEntropyClosed (σ : FaithfulDensityMatrix n) :
    ContinuousOn (fun A : Matrix n n ℂ => exteriorEntropyClosed A σ)
      {A | A.PosSemidef} := by
  have h : ContinuousOn (fun A : Matrix n n ℂ => cfc (fun x : ℝ => x * Real.log x) A)
      {A | A.PosSemidef} :=
    ContinuousOn.cfc_of_mem_nhdsSet _ (s := univ) univ_mem continuousOn_id
      (fun A hA => Matrix.PosSemidef.isHermitian hA) Real.continuous_mul_log.continuousOn
  let tr := Matrix.traceLinearMap n ℂ ℂ
  exact Complex.continuous_re.comp_continuousOn
    (tr.continuous_of_finiteDimensional.comp_continuousOn
      (h.sub (continuousOn_id.mul (continuousOn_const (c := matrixLog σ.matrix σ.posDef)))))

/-- No full-rank assumption is needed for nonnegativity of relative entropy. -/
theorem exteriorEntropyClosed_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (htr : A.trace = 1) (σ : FaithfulDensityMatrix n) :
    0 ≤ exteriorEntropyClosed A σ := by
  apply ge_of_tendsto (exterior_entropyClosed_mix_tendsto hA σ)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with u hu hu₁
  let r := exteriorFaithfulApprox A hA htr σ (show 0 < u from hu) hu₁.le
  change 0 ≤ exteriorEntropyClosed r.matrix σ
  rw [exterior_entropyClosed_faithful]
  exact umegakiEntropy_nonneg r σ

variable [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ)

/-- The complex trace of the generator against the log difference is real. -/
theorem ofReal_gaussianEntropyProduction (ρ : FaithfulDensityMatrix n) :
    (gaussianEntropyProduction hQ p ρ : ℂ) =
      -(gaussianGenerator hQ p ρ.matrix *
        (cfc Real.log ρ.matrix - cfc Real.log (gibbsState Q hQ))).trace := by
  have h : (gaussianGenerator hQ p ρ.matrix).IsHermitian := by
    rw [Matrix.IsHermitian, gaussianGenerator_conjTranspose, ρ.posDef.isHermitian.eq]
  have hd : (cfc Real.log ρ.matrix - cfc Real.log (gibbsState Q hQ)).IsHermitian :=
    (matrixLog_isHermitian _ ρ.posDef).sub (matrixLog_isHermitian _ (gibbsState_posDef Q hQ))
  unfold gaussianEntropyProduction matrixLog
  rw [Complex.ofReal_neg]
  congr 1
  apply Complex.conj_eq_iff_re.mp
  change star (gaussianGenerator hQ p ρ.matrix *
    (cfc Real.log ρ.matrix - cfc Real.log (gibbsState Q hQ))).trace = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, h.eq, hd.eq, Matrix.trace_mul_comm]

variable (hp : ∀ i, (p i).IsHermitian)
include hp

/-- The exact physical state semigroup has the advertised right derivative
of the closed relative entropy at zero, starting from each faithful input. -/
theorem gaussianEntropyProduction_hasDerivWithinAt (ρ : FaithfulDensityMatrix n) :
    HasDerivWithinAt (fun t : ℝ => exteriorEntropyClosed
      (gaussianStateEvolution hQ p t ρ.matrix) (gibbsDensity Q hQ))
      (-gaussianEntropyProduction hQ p ρ) (Ici 0) 0 := by
  have hd := gaussianFaithfulEvolution_entropy_hasDerivWithinAt hQ p hp ρ (le_refl (0 : ℝ))
  rw [gaussianFaithfulEvolution_at_zero] at hd
  apply hd.congr_of_mem _ self_mem_Ici
  intro t ht
  rw [← exterior_entropyClosed_faithful]
  change _ = exteriorEntropyClosed (gaussianStateEvolution hQ p (max 0 t) ρ.matrix) _
  rw [max_eq_right ht]

/-- Both directions of the MLSI and exponential decay equivalence.
In particular, relaxing an initial rank constraint does not change the
exponent. The equivalence holds even before restricting to nonnegative a. -/
theorem gaussian_MLSI_iff_closedEntropy_decay (a : ℝ) :
    (∀ ρ : FaithfulDensityMatrix n, a * umegakiEntropy ρ (gibbsDensity Q hQ) ≤
      gaussianEntropyProduction hQ p ρ) ↔
    (∀ A : Matrix n n ℂ, A.PosSemidef → A.trace = 1 → ∀ t : ℝ, 0 ≤ t →
      exteriorEntropyClosed (gaussianStateEvolution hQ p t A) (gibbsDensity Q hQ) ≤
        Real.exp (-a * t) * exteriorEntropyClosed A (gibbsDensity Q hQ)) := by
  refine ⟨fun h A hA htr _ ht =>
    gaussian_closedEntropy_exp_decay_of_faithful_MLSI hQ p hp a h A hA htr ht, ?_⟩
  intro h ρ
  let D := fun t : ℝ => exteriorEntropyClosed (gaussianStateEvolution hQ p t ρ.matrix)
    (gibbsDensity Q hQ)
  let d := umegakiEntropy ρ (gibbsDensity Q hQ)
  have hD : D 0 = d := by
    have h0 := congrArg FaithfulDensityMatrix.matrix (gaussianFaithfulEvolution_at_zero hQ p hp ρ)
    change gaussianStateEvolution hQ p (max 0 0) ρ.matrix = ρ.matrix at h0
    rw [max_self] at h0
    dsimp only [D]
    rw [h0, exterior_entropyClosed_faithful]
  have hd : HasDerivWithinAt D (-gaussianEntropyProduction hQ p ρ) (Ici 0) 0 :=
    gaussianEntropyProduction_hasDerivWithinAt hQ p hp ρ
  have he : HasDerivWithinAt (fun t : ℝ => Real.exp (-a * t) * d) (-a * d) (Ici 0) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (-a)).exp.mul_const d).hasDerivWithinAt
      (s := Ici 0)
  have hn : (0 : ℝ) ∉ Ioi 0 := lt_irrefl _
  suffices -gaussianEntropyProduction hQ p ρ ≤ -a * d by
    rw [neg_mul, neg_le_neg_iff] at this
    exact this
  apply le_of_tendsto_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' hn).mp hd.Ioi_of_Ici)
    ((hasDerivWithinAt_iff_tendsto_slope' hn).mp he.Ioi_of_Ici)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hbound := h ρ.matrix ρ.posDef.posSemidef ρ.trace_one t (le_of_lt ht)
  rw [exterior_entropyClosed_faithful] at hbound
  rw [slope_def_field, slope_def_field, hD, mul_zero, Real.exp_zero, one_mul]
  exact div_le_div_of_nonneg_right (sub_le_sub hbound (le_refl d)) (sub_nonneg.mpr (le_of_lt ht))

omit hp
namespace Mixing

/-- Exactly the same optimum is attained for contraction, with *every*
density matrix as input and all nonnegative times. -/
theorem optimalMLSI_exp (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L) :
    let h := hamiltonian_isHermitian L b K g
    let σ := gibbsDensity _ h
    IsGreatest {a : ℝ | 0 ≤ a ∧ ∀ A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      A.PosSemidef → A.trace = 1 → ∀ t : ℝ, 0 ≤ t →
        exteriorEntropyClosed (NormedSpace.exp ((t : ℂ) •
          (gaussianGeneratorLinearMap h (pauliProposals L)).toContinuousLinearMap) A) σ ≤
          Real.exp (-a * t) * exteriorEntropyClosed A σ}
      (tfimGaussianOrdinaryMLSI L b K g) := by
  intro h σ
  have eqv (a : ℝ) := gaussian_MLSI_iff_closedEntropy_decay h (pauliProposals L)
    (pauliProposals_isHermitian L) a
  simp only [gaussianStateEvolution_eq_physical_exp] at eqv
  obtain ⟨⟨ha, he⟩, hu⟩ := optimalMLSI L b K g hL
  exact ⟨⟨ha, (eqv _).mp he⟩, fun _ hb => hu ⟨hb.1, (eqv _).mpr hb.2⟩⟩

end Mixing

end TFIMCKG
