module
public import TFIMCKG.OrderedFKAmbientWiredShellMonotone
public import TFIMCKG.OrderedBGWiredDyadicPhysicalLimit
public import TFIMCKG.OrderedFKAmbientFreeDyadicLimit

/-! Thermodynamic wired FK laws on the same countable dyadic carrier as
the free laws. Only retained physical coordinates are compared. For each
fixed finite set of coordinates all sufficiently large halos retain them. -/

public section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology NNReal

/-- On retained coordinates an increasing bounded test decreases as the
wired halo is moved out. -/
theorem orderedFKAmbientWiredShell_test_antitone {I : Type} [Fintype I]
    {r m : ℕ} (hrm : r ≤ m) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (q : I → OrderedFKDyadicIndex OrderedFKAmbientTag)
    (hFit : ∀ i, ∃ z, orderedHaloAmbientRetainedTag r z = (q i).1)
    (F : (I → Bool) → ℝ) (hF : ∀ a, F a ∈ Icc (0 : ℝ) 1) (hm : Monotone F) :
    (∫ C, F (fun i => C (q i)) ∂orderedFKAmbientWiredShellDyadicLaw m K hK g hg) ≤
    ∫ C, F (fun i => C (q i)) ∂orderedFKAmbientWiredShellDyadicLaw r K hK g hg := by
  choose z hz using hFit
  let p (i : I) : OrderedFKDyadicIndex (OrderedHaloPhysicalRetainedTag r) := (z i, (q i).2)
  have he (i : I) : orderedHaloAmbientDyadicRetainedIndex r (p i) = q i := by
    change (orderedHaloAmbientRetainedTag r (z i), (q i).2) = q i
    rw [hz]
  have h := orderedFKAmbientWiredShell_retainedTest_le hrm K g hK hg p F
    (fun a => (abs_of_nonneg (hF a).1).trans_le (hF a).2) (fun a => (hF a).1) hm
  simpa only [he] using h

theorem orderedFKAmbientWiredShell_positive_antitone
    {r m : ℕ} (hrm : r ≤ m) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (S : Finset (OrderedFKDyadicIndex OrderedFKAmbientTag))
    (hFit : ∀ i : S, ∃ z, orderedHaloAmbientRetainedTag r z = i.val.1) :
    (orderedFKAmbientWiredShellDyadicLaw m K hK g hg).real (orderedPositiveRationalCylinder S) ≤
    (orderedFKAmbientWiredShellDyadicLaw r K hK g hg).real (orderedPositiveRationalCylinder S) := by
  let F (a : S → Bool) : ℝ := if ∀ i, a i = true then 1 else 0
  have hF (a) : F a ∈ Icc (0 : ℝ) 1 := by unfold F; split <;> simp
  have hm : Monotone F := by
    intro a b hab
    by_cases ha : ∀ i, a i = true
    · have hb (i : S) : b i = true :=
        Bool.eq_true_of_true_le ((ha i).symm.le.trans (hab i))
      simp only [F, ha, hb, le_refl]
    · exact (show F a = 0 from ite_eq_right ha).trans_le (hF b).1
  have he : (fun C : OrderedFKAmbientDyadicCode => F (fun i : S => C i.val)) =
      (orderedPositiveRationalCylinder S).indicator (1 : OrderedFKAmbientDyadicCode → ℝ) := by
    funext C
    have h : (∀ i : S, C i.val = true) ↔ C ∈ orderedPositiveRationalCylinder S :=
      ⟨fun H i hi => H ⟨i,hi⟩, fun H i => H i.val i.property⟩
    simp only [F, h, indicator_apply, Pi.one_apply]
  have h := orderedFKAmbientWiredShell_test_antitone hrm K g hK hg (fun i : S => i.val)
    hFit F hF hm
  simp only [he, integral_indicator_one (orderedPositiveRationalCylinder_measurable S)] at h
  exact h

theorem orderedFKAmbientWiredShell_positive_limit
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (S : Finset (OrderedFKDyadicIndex OrderedFKAmbientTag)) :
    ∃ p : ℝ, Tendsto
      (fun R => (orderedFKAmbientWiredShellDyadicLaw R K hK g hg).real
        (orderedPositiveRationalCylinder S)) atTop (𝓝 p) := by
  have hFit : ∀ᶠ r : ℕ in atTop, ∀ i : S, ∃ z, orderedHaloAmbientRetainedTag r z = i.val.1 :=
    eventually_all.mpr fun i => orderedHaloAmbientRetainedTag_eventually_fits i.val.1
  obtain ⟨r,hr⟩ := eventually_atTop.mp hFit
  let f R := (orderedFKAmbientWiredShellDyadicLaw R K hK g hg).real
    (orderedPositiveRationalCylinder S)
  have ha : AntitoneOn f (Ici r) := fun a ha _ _ h =>
    orderedFKAmbientWiredShell_positive_antitone h K g hK hg S (hr a ha)
  have hb : BddBelow (f '' Ici r) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    exact measureReal_nonneg
  exact ⟨_, Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici ha hb⟩

/-- Existence of the physical wired dyadic limit in the native shell
convention. The convergence holds on every finite observation. -/
theorem orderedBGWiredDyadicPhysicalInput_exists (K : ℝ) (hK : 0 ≤ K)
    (g : ℝ) (hg : 0 < g) :
    ∃ ν : ProbabilityMeasure OrderedFKAmbientDyadicCode,
      OrderedBGWiredDyadicPhysicalInput K hK g hg ν := by
  let νs (R : ℕ) : ProbabilityMeasure OrderedFKAmbientDyadicCode :=
    ⟨orderedFKAmbientWiredShellDyadicLaw R K hK g hg,
      orderedFKAmbientWiredShellDyadicLaw_isProbability R K hK g hg⟩
  obtain ⟨ν,hν⟩ := orderedProbabilityMeasure_tendsto_of_positive_limits νs
    (orderedFKAmbientWiredShell_positive_limit K g hK hg)
  exact ⟨ν, ⟨orderedMultitimeCylinder_of_weak νs ν hν⟩⟩

/-- Both cylinder-limit fields in the native dyadic comparison are
available simultaneously at every nonnegative coupling. -/
theorem orderedBGNativeDyadicLimits_exist (g : ℝ≥0) (hg : 0 < (g : ℝ)) (v : ℝ) (hv : 0 ≤ v) :
    ∃ free wired : ProbabilityMeasure OrderedFKAmbientDyadicCode,
      OrderedMultitimeCylinderConvergence
        (fun R => orderedFKAmbientFreeDyadicLaw R v hv (g : ℝ) hg) free ∧
      OrderedBGWiredDyadicPhysicalInput v hv (g : ℝ) hg wired := by
  obtain ⟨μ,hμ,_⟩ := orderedFKAmbientFreeDyadic_limit_exists v hv (g : ℝ) hg
  obtain ⟨ν,hν⟩ := orderedBGWiredDyadicPhysicalInput_exists v hv (g : ℝ) hg
  exact ⟨μ, ν, hμ, hν⟩

end TFIMCKG
