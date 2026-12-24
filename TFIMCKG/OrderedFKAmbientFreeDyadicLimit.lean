module
public import TFIMCKG.OrderedFKAmbientDyadicLaw

/-! Fixed-window physical free mark cylinders have an ordinary
thermodynamic limit on one common countable code. This is not yet a
probability measure on decoded locally finite point configurations. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology NNReal ENNReal

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

theorem orderedFKAmbientFreeDyadic_positive_mono (r R : ℕ) (h : r≤R)
    (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g)
    (S : Finset (OrderedFKDyadicIndex OrderedFKAmbientTag))
    (hFit : ∀ z : S,∃ q,orderedFKCenteredTag r q=z.val.1) :
    (orderedFKAmbientFreeDyadicLaw r K hK g hg).real (orderedPositiveRationalCylinder S)≤
      (orderedFKAmbientFreeDyadicLaw R K hK g hg).real (orderedPositiveRationalCylinder S) := by
  rcases eq_or_lt_of_le h with he|hlt
  · subst R
    exact le_rfl
  obtain ⟨dx,dy,fit,center⟩ := orderedFKCenteredFit r R hlt
  let e := orderedFKCenteredBondEmbedding fit
  let v := orderedFKCenteredSiteEmbedding fit
  let q (z : S) := Classical.choose (hFit z)
  have hq (z : S) : orderedFKCenteredTag r (q z)=z.val.1 := Classical.choose_spec (hFit z)
  let q' (z : S) := (e.sumMap v) (q z)
  have hq' (z : S) : orderedFKCenteredTag R (q' z)=z.val.1 :=
    (orderedFKCenteredEmbedding_tag fit center (q z)).trans (hq z)
  rw [orderedFKAmbientFreeDyadicLaw_read r K hK g hg S q hq,
    orderedFKAmbientFreeDyadicLaw_read R K hK g hg S q' hq']
  exact orderedFKDyadicPhysical_positive_embedding v e orderedRectBondSrc orderedRectBondDst
    orderedRectBondSrc orderedRectBondDst (orderedFKCenteredEmbedding_incidence fit)
    (fun _=>K) (fun _=>K) (fun _=>rfl) (fun _=>hK) g hg (fun z=>(q z,z.val.2))

theorem orderedFKAmbientFreeDyadic_positive_limit (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g)
    (S : Finset (OrderedFKDyadicIndex OrderedFKAmbientTag)) :
    ∃ p : ℝ,Tendsto
      (fun R=>(orderedFKAmbientFreeDyadicLaw R K hK g hg).real (orderedPositiveRationalCylinder S))
      atTop (𝓝 p) := by
  have hFit : ∀ᶠ R : ℕ in atTop,∀ z : S,∃ q,orderedFKCenteredTag R q=z.val.1 := by
    apply eventually_all.mpr
    intro z
    exact orderedFKAmbientTag_eventually_fits z.val.1
  obtain ⟨r,hr⟩ := eventually_atTop.mp hFit
  let f (R : ℕ) := (orderedFKAmbientFreeDyadicLaw R K hK g hg).real (orderedPositiveRationalCylinder S)
  have hmono : MonotoneOn f (Set.Ici r) := by
    intro U hU V _ h
    exact orderedFKAmbientFreeDyadic_positive_mono U V h K hK g hg S (hr U hU)
  have hB : BddAbove (f '' Set.Ici r) := by
    refine ⟨1,?_⟩
    rintro _ ⟨R,_,rfl⟩
    let _ : IsProbabilityMeasure (orderedFKAmbientFreeDyadicLaw R K hK g hg) :=
      orderedFKAmbientFreeDyadicLaw_isProbability R K hK g hg
    change (orderedFKAmbientFreeDyadicLaw R K hK g hg).real (orderedPositiveRationalCylinder S)≤1
    rw [measureReal_def,←ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by simp)).2 prob_le_one
  exact ⟨_,Real.tendsto_atTop_csSup_of_monotoneOn_bddAbove_nat_Ici hmono hB⟩

theorem orderedFKAmbientFreeDyadic_limit_exists (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) :
    ∃ μ : ProbabilityMeasure OrderedFKAmbientDyadicCode,
      OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ ∧
      ∀ᵐ C ∂(μ : Measure OrderedFKAmbientDyadicCode),OrderedFKDyadicConsistent orderedFKAmbientIsDeath C := by
  let μs (R : ℕ) : ProbabilityMeasure OrderedFKAmbientDyadicCode :=
    ⟨orderedFKAmbientFreeDyadicLaw R K hK g hg,orderedFKAmbientFreeDyadicLaw_isProbability R K hK g hg⟩
  exact orderedFKDyadic_consistent_limit_exists μs orderedFKAmbientIsDeath
    (fun R=>orderedFKAmbientFreeDyadicLaw_consistent R K hK g hg)
    (orderedFKAmbientFreeDyadic_positive_limit K hK g hg)

end TFIMCKG
