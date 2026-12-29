module

public import TFIMCKG.NewResults.Rods.Characterization
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The trajectory heat-bath gap over all square-integrable observables

The bounded measurable tests defining `rodHeatBathGap` include simple
functions, which are dense in the real L² space. Both the variance and
each integrated conditional variance are continuous quadratic forms on
this space. We extend the Poincaré inequality first, so no approximating
function needs a strictly positive variance.
-/

public section
namespace TFIMCKG

open MeasureTheory ProbabilityTheory

section Projection

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} (μ : Measure Ω)

/-- Squared distance to the subspace of observables measurable with respect to `m`. -/
private noncomputable def rodResidualSq (hm : m ≤ mΩ) (u : Lp ℝ 2 μ) : ℝ :=
  ‖u - (condExpL2 ℝ ℝ hm u).val‖ ^ 2

private theorem rodResidualSq_continuous (hm : m ≤ mΩ) :
    Continuous (rodResidualSq μ hm) :=
  (continuous_id.sub (condExpL2 ℝ ℝ (μ := μ) hm).continuous.subtype_val).norm.pow 2

private theorem rodResidualSq_toLp [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    rodResidualSq μ hm (hf.toLp f) = ∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ := by
  rw [rodResidualSq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (condExpL2 ℝ ℝ hm (hf.toLp f)).val,
    hf.coeFn_toLp, hf.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm] with ω hsub hfω hcond
  simp only [Real.inner_apply, hsub, Pi.sub_apply, hfω, hcond, sq]

end Projection

variable {L : ℕ}

private theorem rodPoincare_iff_L2 (μ : Measure (OrderedUnitRodArray (Site L)))
    [IsProbabilityMeasure μ] (c : ℝ) (f : OrderedUnitRodArray (Site L) → ℝ) (hf : MemLp f 2 μ) :
    c * variance f μ ≤ rodDirichlet μ f ↔
      c * rodResidualSq μ (m := ⊥) bot_le (hf.toLp f) ≤
        ∑ x : Site L, rodResidualSq μ (rodExterior_le x) (hf.toLp f) := by
  rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable, rodDirichlet_eq_sum,
    rodResidualSq_toLp, condExp_bot]
  simp_rw [rodResidualSq_toLp]

/-- Poincaré inequality for the original rate-one heat bath on the full real L² space. -/
theorem rodHeatBathGap_mul_variance_le (L : ℕ) (b : Boundary) (K g : ℝ)
    (hL : 0 < L) (hg : 0 < g) (f : OrderedUnitRodArray (Site L) → ℝ)
    (hf : MemLp f 2 (rodMeasure L b K ⟨g, hg.le⟩)) :
    let μ := rodMeasure L b K ⟨g, hg.le⟩
    rodHeatBathGap L b K g hL hg * variance f μ ≤ rodDirichlet μ f := by
  intro μ
  let γ := rodHeatBathGap L b K g hL hg
  obtain ⟨hμ, _, _, _, hγ⟩ := rodHeatBathGap_characterization L b K g hL hg
  let _ : IsProbabilityMeasure μ := hμ
  apply (rodPoincare_iff_L2 μ γ f hf).mpr
  let P (u : Lp ℝ 2 μ) := γ * rodResidualSq μ (m := ⊥) bot_le u ≤
    ∑ x : Site L, rodResidualSq μ (rodExterior_le x) u
  have hclosed : IsClosed {u | P u} :=
    isClosed_le (continuous_const.mul (rodResidualSq_continuous μ (m := ⊥) bot_le))
      (continuous_finsetSum _ fun x _ => rodResidualSq_continuous μ (rodExterior_le x))
  have hd := Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) (p := 2) ENNReal.ofNat_ne_top
  refine hd.induction_on (p := P) (hf.toLp f) hclosed ?_
  intro s
  let F := Lp.simpleFunc.toSimpleFunc s
  obtain ⟨B, hB⟩ := (F.finite_range.image abs).bddAbove
  have hb : ∀ ω, |F ω| ≤ B := fun ω => hB ⟨F ω, Set.mem_range_self ω, rfl⟩
  have hs : (Lp.simpleFunc.memLp s).toLp F = s.val :=
    congrArg Subtype.val (Lp.simpleFunc.toLp_toSimpleFunc s)
  rw [← hs]
  exact (rodPoincare_iff_L2 μ γ F (Lp.simpleFunc.memLp s)).mp
    (hγ.1 F F.measurable ⟨B, hb⟩)

/-- The Rayleigh formula over all real L² observables of positive variance.
The numerator sums conditional variances over sites, with no volume normalization. -/
theorem rodHeatBathGap_eq_sInf_memLp (L : ℕ) (b : Boundary) (K g : ℝ)
    (hL : 0 < L) (hg : 0 < g) :
    let μ := rodMeasure L b K ⟨g, hg.le⟩
    rodHeatBathGap L b K g hL hg =
      sInf {r : ℝ | ∃ f : OrderedUnitRodArray (Site L) → ℝ,
        MemLp f 2 μ ∧ 0 < variance f μ ∧ r = rodDirichlet μ f / variance f μ} := by
  intro μ
  obtain ⟨hμ, hn, _, _, _⟩ := rodHeatBathGap_characterization L b K g hL hg
  let _ : IsProbabilityMeasure μ := hμ
  let S := {r : ℝ | ∃ f : OrderedUnitRodArray (Site L) → ℝ,
    MemLp f 2 μ ∧ 0 < variance f μ ∧ r = rodDirichlet μ f / variance f μ}
  have hsub : rodRayleighSet μ ⊆ S := by
    rintro r ⟨f, hfm, hb, hv, hq⟩
    exact ⟨f, rodTest_memLp μ f hfm hb, hv, hq⟩
  have hbound : ∀ r ∈ S, rodHeatBathGap L b K g hL hg ≤ r := by
    rintro r ⟨f, hf, hv, rfl⟩
    exact (le_div_iff₀ hv).mpr (rodHeatBathGap_mul_variance_le L b K g hL hg f hf)
  exact le_antisymm (le_csInf (hn.mono hsub) hbound)
    (csInf_le_csInf ⟨_, hbound⟩ hn hsub)

end TFIMCKG
