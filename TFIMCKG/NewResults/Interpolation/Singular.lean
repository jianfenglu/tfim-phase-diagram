module

public import TFIMCKG.NewResults.ShortRoot.Recovery
import TFIMCKG.ExteriorSingularVariational

/-! Extension of the filtered estimate to singular states in Appendix L.2.2,
p. 157, L5786. The limit is taken separately for each real clock time. -/

public section
namespace TFIMCKG
open Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContinuousFunctionalCalculus
  Topology NNReal

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem shortRoot_posDef_approx {Y : Matrix n n ℂ} (hY : Y.PosSemidef)
    (hn : ‖gaussianVectorizeEquiv n Y‖ = 1) :
    ∃ Z : ℝ → Matrix n n ℂ, Tendsto Z (𝓝[>] 0) (𝓝 Y) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (Z t).PosDef ∧ ‖gaussianVectorizeEquiv n (Z t)‖ = 1 := by
  let X (t : ℝ) := Y + t • (1 : Matrix n n ℂ)
  let d (t : ℝ) := ‖gaussianVectorizeEquiv n (X t)‖
  have hX : Tendsto X (𝓝[>] 0) (𝓝 Y) := by
    have h : Continuous X := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [X, zero_smul, add_zero] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hd : Tendsto d (𝓝[>] 0) (𝓝 1) := by
    rw [← hn]
    exact (((gaussianVectorizeEquiv n).toLinearMap.continuous_of_finiteDimensional.tendsto
      Y).comp hX).norm
  refine ⟨fun t => (d t)⁻¹ • X t, ?_, ?_⟩
  · simpa only [inv_one, one_smul] using (hd.inv₀ one_ne_zero).smul hX
  · filter_upwards [self_mem_nhdsWithin, hd.eventually (lt_mem_nhds zero_lt_one)] with t ht ht'
    have ht0 : 0 < t := ht
    have hd0 : 0 < d t := ht'
    refine ⟨(Matrix.PosDef.posSemidef_add hY (Matrix.PosDef.one.smul ht0)).smul
      (inv_pos.mpr hd0), ?_⟩
    rw [LinearMapClass.map_smul_of_tower, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd0).le]
    exact inv_mul_cancel₀ hd0.ne'

private theorem shortRoot_rpow_continuousOn {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun X : Matrix n n ℂ => (X^2)^s) {X | X.PosSemidef} := by
  simp only [CFC.rpow_def]
  exact ContinuousOn.cfc_nnreal_of_mem_nhdsSet (fun x : ℝ≥0 => x^s)
    (s := Set.univ) univ_mem (continuous_id.pow 2).continuousOn
    (fun X hX => ((show X.PosSemidef from hX).pow 2).nonneg)
    (NNReal.continuous_rpow_const hs).continuousOn

private theorem shortRoot_schattenEven_continuous (m : ℕ) :
    Continuous (schattenEven (n := n) m) := by
  let tr := Matrix.traceLinearMap n ℂ ℂ
  exact (Real.continuous_rpow_const (q := (2 * (m : ℝ))⁻¹)).comp <|
    Complex.continuous_re.comp <| tr.continuous_of_finiteDimensional.comp <|
      (continuous_star.mul continuous_id).pow m

variable [Nonempty n] {Q S : Matrix n n ℂ}

private theorem shortRoot_proposal_continuous (hQ : Q.IsHermitian) (hS : S.IsHermitian) :
    Continuous (gaussianParentProposalForm Q S) := by
  have h := exterior_parentEnergy_continuous hQ (fun _ : Unit => S) (fun _ => hS)
  change Continuous (fun X => gaussianParentForm Q (fun _ : Unit => S) X) at h
  simpa only [gaussianParentForm, Fintype.sum_unique] using h

/-- The filtered proposal estimate for positive definite matrices extends
to the positive semidefinite cone with the same constant and exponent. -/
theorem shortRootClockDefect_le_of_posDef {m : ℕ} (hm : 0 < m)
    (hQ : Q.IsHermitian) (hS : S.IsHermitian) (T : Matrix n n ℂ) {C : ℝ} (_hC : 0 ≤ C)
    (hpd : ∀ X : Matrix n n ℂ, X.PosDef → ‖gaussianVectorizeEquiv n X‖ = 1 →
      let s := (2 * (m : ℝ))⁻¹
      shortRootClockDefect m Q ((X^2)^s) T s ≤ C * (gaussianParentProposalForm Q S X)^s)
    (Y : Matrix n n ℂ) (hY : Y.PosSemidef) (hn : ‖gaussianVectorizeEquiv n Y‖ = 1) :
    let s := (2 * (m : ℝ))⁻¹
    shortRootClockDefect m Q ((Y^2)^s) T s ≤ C * (gaussianParentProposalForm Q S Y)^s := by
  let s := (2 * (m : ℝ))⁻¹
  have hs : 0 ≤ s := by unfold s; positivity
  obtain ⟨Z, hZ, hpos⟩ := shortRoot_posDef_approx hY hn
  have hZW : Tendsto Z (𝓝[>] 0) (𝓝[{X | X.PosSemidef}] Y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hZ, hpos.mono fun _ h => h.1.posSemidef⟩
  have hR : Tendsto (fun t => ((Z t)^2)^s) (𝓝[>] 0) (𝓝 ((Y^2)^s)) :=
    ((shortRoot_rpow_continuousOn hs) Y hY).tendsto.comp hZW
  have hq : Tendsto (fun t => C * (gaussianParentProposalForm Q S (Z t))^s) (𝓝[>] 0)
      (𝓝 (C * (gaussianParentProposalForm Q S Y)^s)) :=
    tendsto_const_nhds.mul
      ((((shortRoot_proposal_continuous hQ hS).tendsto Y).comp hZ).rpow_const (.inr hs))
  refine ciSup_le fun v => ?_
  have hclock : Continuous (fun R => shortRootClock Q R T s v) :=
    (continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const)
  have hleft := ((shortRoot_schattenEven_continuous m).comp hclock).tendsto ((Y^2)^s)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hleft.comp hR)) hq
  filter_upwards [hpos] with t ht
  exact (shortRootClock_le_defect hm hs hQ (((Z t)^2)^s) T v).trans (hpd (Z t) ht.1 ht.2)

end TFIMCKG
