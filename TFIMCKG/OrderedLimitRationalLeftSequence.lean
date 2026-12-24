module
public import TFIMCKG.OrderedLimitRationalShortIntervals
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The measured left-endpoint agreement needs a short-interval estimate;
bounded variation alone does not rule out a singleton exceptional bit at
a fixed rational time. This only registers agreement on cofinal deterministic
left sequences. The circle seam is kept separate (the rational carrier is
[0,1), so 1 is not a cylinder coordinate). -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical NNReal NNRat ENNReal Topology

theorem orderedLimit_leftSequence_bit_eventually_equal (z : ℤ×ℤ) (wall : OrderedBoxWall)
    (pad : Bool) (g : ℝ≥0) (K : ℝ) (q : ℕ→OrderedWorldlineRationalTime)
    (b : OrderedWorldlineRationalTime)
    (hab : ∀ n,(q n).val≤b.val) (hsum : Summable (fun n=> (b.val:ℝ)-((q n).val:ℝ)))
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    ∀ᵐ X ∂μ,∀ᶠ n in atTop,X (z,q n)=X (z,b) := by
  let S (n : ℕ) : Set OrderedGlobalRationalPath := {X | X (z,q n)≠X (z,b)}
  let C := Real.exp (8*|K|+(g:ℝ))*(g:ℝ)
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_eq_fun (measurable_pi_apply (z,q n)) (measurable_pi_apply (z,b))).compl
  have hReal (n : ℕ) : μ.real (S n)≤C*((b.val:ℝ)-((q n).val:ℝ)) := by
    have he : (S n).indicator (1:OrderedGlobalRationalPath→ℝ) =
        fun X=>orderedRodEndpointMismatch (q n) b (orderedGlobalRationalRod z X) := by
      funext X
      by_cases h : X (z,q n)=X (z,b) <;>
        simp [S,orderedRodEndpointMismatch,orderedGlobalRationalRod,h]
    have h := orderedLimitRationalEndpointMismatch_expectation z wall pad g K (q n) b (hab n) μ hConv
    rw [←he,integral_indicator (hS n)] at h
    simpa [integral_const,measureReal_restrict_apply_univ] using h
  have hENN (n : ℕ) : μ (S n)≤ENNReal.ofReal (C*((b.val:ℝ)-((q n).val:ℝ))) := by
    calc
      _ = ENNReal.ofReal (μ.real (S n)) := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hReal n)
  have hfinite : (∑' n,μ (S n))≠∞ :=
    ne_of_lt ((ENNReal.tsum_le_tsum hENN).trans_lt (hsum.mul_left C).tsum_ofReal_lt_top)
  filter_upwards [ae_eventually_notMem hfinite] with X hX
  filter_upwards [hX] with n hn
  exact not_not.mp hn

theorem orderedLimit_exists_geometricLeftSequence (z : ℤ×ℤ) (wall : OrderedBoxWall)
    (pad : Bool) (g : ℝ≥0) (K : ℝ)
    (b : OrderedWorldlineRationalTime) (hb : 0<(b.val:ℝ))
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    ∃ q : ℕ→OrderedWorldlineRationalTime,
      (∀ n,0<(b.val:ℝ)-((q n).val:ℝ) ∧ (b.val:ℝ)-((q n).val:ℝ)≤(1/2:ℝ)^n) ∧
      (∀ᵐ X ∂μ,∀ᶠ n in atTop,X (z,q n)=X (z,b)) := by
  have h1 : (b.val:ℝ)≤1 := by exact_mod_cast b.property.le
  have he (n : ℕ) : ∃ q : OrderedWorldlineRationalTime,
      max 0 ((b.val:ℝ)-(1/2:ℝ)^n)<(q.val:ℝ) ∧ (q.val:ℝ)<(b.val:ℝ) :=
    orderedWorldline_exists_rational_between h1 (le_max_left 0 _)
      (max_lt hb (sub_lt_self _ (by positivity)))
  choose q hq₁ hq₂ using he
  have hGap (n : ℕ) : 0<(b.val:ℝ)-((q n).val:ℝ) ∧
      (b.val:ℝ)-((q n).val:ℝ)≤(1/2:ℝ)^n := by
    have h := (le_max_right 0 _).trans_lt (hq₁ n)
    exact ⟨sub_pos.mpr (hq₂ n),by linarith⟩
  have hs : Summable (fun n=>(b.val:ℝ)-((q n).val:ℝ)) :=
    Summable.of_nonneg_of_le (fun n=>(hGap n).1.le) (fun n=>(hGap n).2)
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1))
  exact ⟨q,hGap,orderedLimit_leftSequence_bit_eventually_equal z wall pad g K q b
    (fun n=>by exact_mod_cast (hq₂ n).le) hs μ hConv⟩

end TFIMCKG
