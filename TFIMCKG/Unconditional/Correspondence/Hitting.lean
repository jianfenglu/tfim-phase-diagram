module

public import TFIMCKG.Unconditional.Correspondence.Conversions
public import TFIMCKG.ExteriorClosedProjection
import all TFIMCKG.Unconditional.Mixing.Initial

/-!
# Attainment in the worst-case definition

The supremum over input states is a maximum. The set of qualifying
nonnegative times is a closed ray and the mixing time is its minimum.
-/

public section
namespace TFIMCKG.Mixing
open Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

/-- Compactness for the full set of inputs, singular or faithful. -/
theorem compact_states (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    IsCompact {ρ : Matrix n n ℂ | ρ.PosSemidef ∧ ρ.trace = 1} := by
  have hc : IsClosed {ρ : Matrix n n ℂ | ρ.PosSemidef} := by
    simp_rw [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_Ici
  have ht : IsClosed {ρ : Matrix n n ℂ | ρ.trace = 1} :=
    isClosed_eq (Matrix.traceLinearMap n ℂ ℂ).continuous_of_finiteDimensional continuous_const
  apply (isCompact_closedBall (0 : Matrix n n ℂ) 1).of_isClosed_subset (hc.inter ht)
  intro ρ hρ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg ρ hρ.1.nonneg).mpr (state_le_one hρ.1 hρ.2)

/-- For each time some input state realizes the supremum over all states. -/
theorem max_distance (L : ℕ) (b : Boundary) (K g t : ℝ) :
    IsGreatest (distances L b K g t) (sSup (distances L b K g t)) := by
  let h := hamiltonian_isHermitian L b K g
  let σ := gibbsDensity _ h
  let f := fun ρ => matrixTraceNorm (gaussianStateEvolution h (pauliProposals L) t ρ -
    σ.matrix) / 2
  have hf : Continuous f :=
    (exterior_matrixTraceNorm_continuous.comp
      ((gaussianStateEvolution h (pauliProposals L) t).continuous_of_finiteDimensional.sub
        continuous_const)).div_const 2
  obtain ⟨ρ,hρ,hmax⟩ := (compact_states (SpinConfig (Site L))).exists_isMaxOn
    ⟨σ.matrix, σ.posDef.posSemidef, σ.trace_one⟩ hf.continuousOn
  have H : IsGreatest (distances L b K g t) (f ρ) := by
    refine ⟨⟨ρ,hρ.1,hρ.2,rfl⟩,?_⟩
    rintro _ ⟨A,hA,htr,rfl⟩
    exact hmax (show A ∈ _ from ⟨hA,htr⟩)
  rw [H.csSup_eq]
  exact H

/-- Positive-time trace-norm contractivity makes the criterion persistent. -/
theorem mixed_mono_time {L : ℕ} {b : Boundary} {K g ε s t : ℝ}
    (hst : s ≤ t) (hm : Mixed L b K g ε s) : Mixed L b K g ε t := by
  intro ρ hρ htr
  let h := hamiltonian_isHermitian L b K g
  let p := pauliProposals L
  let T := gaussianStateEvolution h p
  have hcomp : T (t-s) (T s ρ) = T t ρ := by
    dsimp only [T]
    rw [gaussianStateEvolution_eq_physical_exp, gaussianStateEvolution_eq_physical_exp,
      gaussianStateEvolution_eq_physical_exp]
    let A := (gaussianGeneratorLinearMap h p).toContinuousLinearMap
    have hmul : Commute (((t-s : ℝ) : ℂ) • A) ((s : ℂ) • A) := by
      change _ * _ = _ * _
      ext X : 1
      simp only [mul_apply_eq_comp, smul_apply, map_smul]
      exact smul_comm _ _ _
    let V := SpinCutMatrix (Site L) →L[ℂ] SpinCutMatrix (Site L)
    let +nondep : NormedAlgebra ℚ V := .restrictScalars ℚ ℂ _
    have hc := NormedSpace.exp_add_of_commute (𝔸 := V) hmul
    have he : ((t-s : ℝ) : ℂ) • A + (s : ℂ) • A = (t : ℂ) • A := by
      ext X : 1
      change ((t-s : ℝ) : ℂ) • A X + (s : ℂ) • A X = (t : ℂ) • A X
      rw [← add_smul, ← Complex.ofReal_add, sub_add_cancel]
    rw [he] at hc
    exact DFunLike.congr_fun hc.symm ρ
  have hu := gaussianStateEvolution_trace_norm_contractive h p (pauliProposals_isHermitian L)
    (t-s) (sub_nonneg.mpr hst) (T s ρ - gibbsState _ h)
  rw [map_sub, gaussianStateEvolution_gibbs h p (pauliProposals_isHermitian L)] at hu
  exact (div_le_div_of_nonneg_right (hcomp ▸ hu) (by norm_num : (0:ℝ) ≤ 2)).trans (hm ρ hρ htr)

/-- The hitting set is closed, by continuity for each individual input.
This argument does not require uniform convergence over the inputs. -/
theorem closed_times (L : ℕ) (b : Boundary) (K g ε : ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ Mixed L b K g ε t} := by
  let h := hamiltonian_isHermitian L b K g
  suffices hc : IsClosed {t : ℝ | Mixed L b K g ε t} from
    (isClosed_Ici (a := (0:ℝ))).inter hc
  unfold Mixed
  simp only [ofPred_forall]
  refine isClosed_iInter fun ρ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  have ht : Continuous (fun t => gaussianStateEvolution h (pauliProposals L) t ρ) :=
    continuous_iff_continuousAt.mpr fun t =>
      (gaussianStateEvolution_hasDerivAt h (pauliProposals L) ρ t).continuousAt
  exact isClosed_le ((exterior_matrixTraceNorm_continuous.comp
    (ht.sub continuous_const)).div_const 2) continuous_const

/-- Even for signed finite couplings the set is nonempty at every positive
accuracy, by choosing a sufficiently late time in the entropy estimate. -/
theorem first_mixing_time (L : ℕ) (b : Boundary) (K g ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    IsLeast {t : ℝ | 0 ≤ t ∧ Mixed L b K g ε t} (mixingTime L b K g ε) := by
  apply (closed_times L b K g ε).isLeast_csInf _ ⟨0,fun _ h => h.1⟩
  let α := tfimGaussianOrdinaryMLSI L b K g
  let B := (L : ℝ)^2 * Real.log 2 + 2 * ‖hamiltonian L b K g‖
  let t := max 0 ((Real.log (1+B) + 2 * Real.log (1/ε)) / α)
  have ht : 0 ≤ t := le_max_left _ _
  have ha : 0 < α := (conversions_at_gibbs_minimum L b K g hL).2.2.2.2.1
  have hB : 0 ≤ B := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    dsimp only [B]
    positivity
  refine ⟨t,ht,?_⟩
  intro ρ hρ htr
  apply gaussian_half_trace_le_of_MLSI (hamiltonian_isHermitian L b K g) (pauliProposals L)
    (pauliProposals_isHermitian L) α B ε t ha hB hε ht
    (optimalMLSI L b K g hL).1.2 _ (le_max_right _ _) hρ htr
  intro η
  exact (exterior_entropyClosed_faithful η _).symm.trans_le
    (entropy_le_opNorm L b K g η.matrix η.posDef.posSemidef η.trace_one)

/-- Exactly the closed ray starting at the infimum, expressed using the
worst-case supremum in the manuscript. -/
theorem times_eq_closed_ray (L : ℕ) (b : Boundary) (K g ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    {t : ℝ | 0 ≤ t ∧ sSup (distances L b K g t) ≤ ε} = Ici (mixingTime L b K g ε) := by
  obtain ⟨⟨ht,hm⟩,hl⟩ := first_mixing_time L b K g ε hL hε
  ext t
  constructor
  · rintro ⟨ht',hd⟩
    exact hl ⟨ht', (mixed_iff_sup ht').mpr hd⟩
  · intro hu
    exact ⟨ht.trans hu, (mixed_iff_sup (ht.trans hu)).mp (mixed_mono_time hu hm)⟩

/-- Relaxing a positive tolerance cannot increase the mixing time. -/
theorem mixingTime_antitoneOn (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L) :
    AntitoneOn (mixingTime L b K g) (Ioi 0) := by
  intro ε he δ _ hed
  obtain ⟨ht,hm⟩ := (first_mixing_time L b K g ε hL he).1
  exact upper ht (fun ρ hρ htr => (hm ρ hρ htr).trans hed)

end TFIMCKG.Mixing
