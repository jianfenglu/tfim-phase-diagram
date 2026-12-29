module
public import TFIMCKG.Unconditional.Agreement.Cylinder
public import TFIMCKG.OrderedNativeFromBGNonexceptional

/-! The actual free and wired dyadic limits agree outside a countable
exceptional set. Supply the same pair indexed in raw bridge/cut units for
the ordered comparison. -/
public section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology NNReal

/-- A vanishing bridge-density gap determines the entire joint dyadic law. -/
theorem Agreement.limits_eq {K g : ℝ} (hK : 0 < K) (hg : 0 < g)
    (hd : Tendsto (Agreement.densityGap K g) (Agreement.sample : Filter (ℕ × ℕ)) (𝓝 0))
    (free wired : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hf : OrderedMultitimeCylinderConvergence
      (fun R => orderedFKAmbientFreeDyadicLaw R K hK.le g hg) free)
    (hw : OrderedBGWiredDyadicPhysicalInput K hK.le g hg wired) :
    free = wired := by
  apply ProbabilityMeasure.toMeasure_injective
  apply orderedPositiveRationalCylinders_ext
  intro S
  let F (a : S → Bool) : ℝ := if ∀ i, a i = true then 1 else 0
  have hF (a) : F a ∈ Set.Icc (0:ℝ) 1 := by unfold F; split <;> simp
  have he : (fun C : OrderedFKAmbientDyadicCode => F (fun i : S => C i.val)) =
      (orderedPositiveRationalCylinder S).indicator (1 : OrderedFKAmbientDyadicCode → ℝ) := by
    funext C
    have h : (∀ i : S, C i.val = true) ↔ C ∈ orderedPositiveRationalCylinder S :=
      ⟨fun H i hi => H ⟨i,hi⟩, fun H i => H i.val i.property⟩
    simp only [F, h, Set.indicator_apply, Pi.one_apply]
  have h := Agreement.integral_eq hK hg hd free wired hf hw (fun i : S => i.val) F hF
  simp only [he, integral_indicator_one (orderedPositiveRationalCylinder_measurable S)] at h
  exact h

/-- Agreement of any two genuine thermodynamic limits at fixed positive
transverse field. The countable exceptional set also includes zero. -/
theorem orderedBGNativeDyadicLimits_countable {g : ℝ} (hg : 0 < g) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ (K : ℝ) (hK : 0 ≤ K), K ∉ S →
      ∀ free wired : ProbabilityMeasure OrderedFKAmbientDyadicCode,
        OrderedMultitimeCylinderConvergence
          (fun R => orderedFKAmbientFreeDyadicLaw R K hK g hg) free →
        OrderedBGWiredDyadicPhysicalInput K hK g hg wired → free = wired := by
  obtain ⟨S,hS,h⟩ := Agreement.densityGap_countable hg
  refine ⟨insert 0 S, hS.insert _, ?_⟩
  intro K hK hgood free wired hf hw
  have hpos := lt_of_le_of_ne hK (fun e => hgood (Set.mem_insert_iff.mpr (.inl e.symm)))
  exact Agreement.limits_eq hpos hg (h K hpos (fun he => hgood (Set.mem_insert_of_mem _ he)))
    free wired hf hw

/-- Simultaneous registration for *every* nonnegative physical coupling,
using the raw-ratio indexing of the ordered endpoint. The exceptional set
is needed only for the equality. -/
theorem orderedBGNativeDyadicCountableAgreement (g : ℝ≥0) (hg : 0 < (g : ℝ)) :
    ∃ (exceptional : Set ℝ) (free wired : ℝ → ProbabilityMeasure OrderedFKAmbientDyadicCode),
      OrderedBGCountableAgreement
        (fun ρ => (free ρ : Measure OrderedFKAmbientDyadicCode))
        (fun ρ => (wired ρ : Measure OrderedFKAmbientDyadicCode)) exceptional ∧
      ∀ (v : ℝ) (hv : 0 ≤ v),
        OrderedMultitimeCylinderConvergence
          (fun R => orderedFKAmbientFreeDyadicLaw R v hv (g:ℝ) hg)
          (free (orderedBGRawRatio (g:ℝ) v)) ∧
        OrderedBGWiredDyadicPhysicalInput v hv (g:ℝ) hg (wired (orderedBGRawRatio (g:ℝ) v)) := by
  obtain ⟨S,hS,hgood⟩ := orderedBGNativeDyadicLimits_countable hg
  let v (ρ : ℝ) := max 0 ((g:ℝ) * ρ / 2)
  have hv (ρ) : 0 ≤ v ρ := le_max_left _ _
  choose free wired h using fun ρ => orderedBGNativeDyadicLimits_exist g hg (v ρ) (hv ρ)
  refine ⟨orderedBGRawRatio (g:ℝ) '' S, free, wired, ⟨hS.image _, ?_⟩, ?_⟩
  · intro ρ hρ hρ'
    have he : orderedBGRawRatio (g:ℝ) (v ρ) = ρ := by
      rw [orderedBGRawRatio, show v ρ = (g:ℝ) * ρ / 2 from max_eq_right (by positivity)]
      field_simp
    have hs : v ρ ∉ S := fun hs => hρ' ⟨v ρ, hs, he⟩
    rw [hgood (v ρ) (hv ρ) hs (free ρ) (wired ρ) (h ρ).1 (h ρ).2]
  · intro K hK
    have he : v (orderedBGRawRatio (g:ℝ) K) = K := by
      unfold v orderedBGRawRatio
      rw [show (g:ℝ) * (2*K/(g:ℝ)) / 2 = K by field_simp, max_eq_right hK]
    have h' := h (orderedBGRawRatio (g:ℝ) K)
    simpa only [he] using h'

end TFIMCKG
