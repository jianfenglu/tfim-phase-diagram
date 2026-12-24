module
public import TFIMCKG.OrderedFKDyadicVolumeComparison
public import TFIMCKG.OrderedFKAmbientFreeDyadicLimit
public import TFIMCKG.OrderedFKWindowJointQuery
public import TFIMCKG.OrderedFKDyadicLocalConnectivity

/-! Domain domination for an arbitrary positive finite observable of
a fitted ambient window, not merely all-positive single cylinders.
This applies at each fixed dyadic resolution; the tail comparison
requires the separately supplied finite-resolution approximation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology BigOperators

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

variable {I V E A : Type}

theorem orderedFKAmbientDyadicFiniteTest_integral_read [Fintype I]
    (R : ℕ) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g)
    (q : I→OrderedFKDyadicIndex OrderedFKAmbientTag)
    (F : (I→Bool)→ℝ)
    (z : I→OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))
    (hz : ∀ i,orderedFKCenteredTag R (z i)=(q i).1) :
    (∫ C,F (fun i=>C (q i)) ∂orderedFKAmbientFreeDyadicLaw R K hK g hg)=
      ∫w,orderedFKDyadicTestCircle (fun i=>(z i,(q i).2)) F w
      ∂orderedPhysicalFKFreeMarkLaw (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
        (fun _=>K) (fun _=>hK) g hg := by
  unfold orderedFKAmbientFreeDyadicLaw
  have hF : Measurable (fun C : OrderedFKAmbientDyadicCode=>F (fun i=>C (q i))) :=
    (measurable_of_finite F).comp (Measurable.of_eval (fun i=>measurable_pi_apply (q i)))
  rw [integral_map (orderedFKAmbientDyadicReadout_measurable R).aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  unfold orderedFKDyadicTestCircle
  apply congrArg F
  funext i
  exact orderedFKAmbientDyadicReadout_registered R w (q i) (z i) (hz i)

theorem orderedFKAmbientDyadicFiniteTest_integral_mono [Fintype I]
    (r R : ℕ) (h : r≤R) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g)
    (q : I→OrderedFKDyadicIndex OrderedFKAmbientTag)
    (hFit : ∀ i,∃ z,orderedFKCenteredTag r z=(q i).1)
    (F : (I→Bool)→ℝ) (hF : ∀ b,F b∈Set.Icc (0:ℝ) 1) (hFm : Monotone F) :
    (∫ C,F (fun i=>C (q i)) ∂orderedFKAmbientFreeDyadicLaw r K hK g hg)≤
    ∫ C,F (fun i=>C (q i)) ∂orderedFKAmbientFreeDyadicLaw R K hK g hg := by
  rcases eq_or_lt_of_le h with he|hlt
  · subst R
    exact le_rfl
  obtain ⟨dx,dy,fit,hcenter⟩ := orderedFKCenteredFit r R hlt
  let ev := orderedFKCenteredSiteEmbedding fit
  let ee := orderedFKCenteredBondEmbedding fit
  let z (i : I) := Classical.choose (hFit i)
  have hz (i : I) : orderedFKCenteredTag r (z i)=(q i).1 := Classical.choose_spec (hFit i)
  let z' (i : I) := ee.sumMap ev (z i)
  have hz' (i : I) : orderedFKCenteredTag R (z' i)=(q i).1 :=
    (orderedFKCenteredEmbedding_tag fit hcenter (z i)).trans (hz i)
  rw [orderedFKAmbientDyadicFiniteTest_integral_read r K hK g hg q F z hz,
    orderedFKAmbientDyadicFiniteTest_integral_read R K hK g hg q F z' hz']
  exact orderedFKDyadicTestPhysical_embedding ev ee orderedRectBondSrc orderedRectBondDst
    orderedRectBondSrc orderedRectBondDst (orderedFKCenteredEmbedding_incidence fit)
    (fun _=>K) (fun _=>K) (fun _=>rfl) (fun _=>hK) g hg (fun i=>(z i,(q i).2)) F hF hFm

theorem orderedFKAmbientDyadicFiniteTest_integral_limit [Fintype I]
    (μs : ℕ→Measure OrderedFKAmbientDyadicCode) (μ : Measure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence μs μ)
    (q : I→OrderedFKDyadicIndex OrderedFKAmbientTag) (F : (I→Bool)→ℝ) :
    Tendsto (fun R=>∫ C,F (fun i=>C (q i)) ∂μs R) atTop
      (𝓝 (∫ C,F (fun i=>C (q i)) ∂μ)) := by
  let S := Finset.univ.image q
  let k (i : I) : S := ⟨q i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  exact hμ S (fun C=>F (C∘k))

def orderedFKWindowDyadicLabel (f : E⊕V→OrderedFKAmbientTag) (n : ℕ) :
    GraphFKEdge V E (orderedFKDyadicMeshSize n)→OrderedFKDyadicIndex OrderedFKAmbientTag
  | .inl (e,j)=> (f (.inl e),n,j.val)
  | .inr (x,j)=> (f (.inr x),n,j.val)

theorem orderedFKWindowDyadicLabel_read (f : E⊕V→OrderedFKAmbientTag)
    (n : ℕ) (C : OrderedFKAmbientDyadicCode) :
    (fun j=>C (orderedFKWindowDyadicLabel f n j))=
      orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f C) n := by
  funext z
  cases z <;> rfl

variable [Fintype V] [Fintype E]

theorem orderedFKAmbientWindowJoint_dyadic_domination
    (r : ℕ) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g)
    (μ : Measure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (f : E⊕V→OrderedFKAmbientTag) (hFit : ∀ a,∃ z,orderedFKCenteredTag r z=f a)
    (s d : E→V) (Q : Finset ℝ) (S : Finset A) (F : A→OrderedFKWindowAtom V E Q) (n : ℕ) :
    (orderedFKAmbientFreeDyadicLaw r K hK g hg).real
      {C | orderedFKWindowJoint_dyadic s d Q S F (orderedFKDyadicRestrict f C) n}≤
    μ.real {C | orderedFKWindowJoint_dyadic s d Q S F (orderedFKDyadicRestrict f C) n} := by
  let D := {C | orderedFKWindowJoint_dyadic s d Q S F (orderedFKDyadicRestrict f C) n}
  have hR : Measurable (orderedFKDyadicRestrict f) :=
    Measurable.of_eval fun z=>measurable_pi_apply (f z.1,z.2)
  have hD : MeasurableSet D := hR (orderedFKWindowJoint_dyadic_measurable s d Q S F n)
  let q := orderedFKWindowDyadicLabel f n
  let A₀ : (GraphFKEdge V E (orderedFKDyadicMeshSize n)→Bool)→ℝ :=
    fun ω=>if orderedFKWindowJoint_mesh s d Q S F ω then 1 else 0
  have hA₀ (ω : GraphFKEdge V E (orderedFKDyadicMeshSize n)→Bool) : A₀ ω∈Set.Icc (0:ℝ) 1 := by
    unfold A₀
    split <;> norm_num
  have hAmon : Monotone A₀ := by
    intro ω η h
    unfold A₀
    by_cases hw : orderedFKWindowJoint_mesh s d Q S F ω
    · simp [hw,orderedFKWindowJoint_mesh_mono s d Q S F h hw]
    · by_cases he : orderedFKWindowJoint_mesh s d Q S F η <;> simp [hw,he]
  have hFitq (i : GraphFKEdge V E (orderedFKDyadicMeshSize n)) :
      ∃ z,orderedFKCenteredTag r z=(q i).1 := by
    rcases i with ⟨e,j⟩|⟨x,j⟩
    · exact hFit (.inl e)
    · exact hFit (.inr x)
  have hI (ν : Measure OrderedFKAmbientDyadicCode) :
      (∫ C,A₀ (fun i=>C (q i)) ∂ν)=ν.real D := by
    rw [←integral_indicator_one hD]
    apply integral_congr_ae
    apply ae_of_all
    intro C
    change A₀ (fun i=>C (q i))=D.indicator 1 C
    rw [show (fun i=>C (q i))=orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f C) n
      from orderedFKWindowDyadicLabel_read f n C]
    by_cases h : orderedFKWindowJoint_mesh s d Q S F
      (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f C) n) <;>
      simp [A₀,D,Set.indicator,orderedFKWindowJoint_dyadic,h]
  have hconv := orderedFKAmbientDyadicFiniteTest_integral_limit _ _ hμ q A₀
  simp_rw [hI] at hconv
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hconv
  filter_upwards [eventually_ge_atTop r] with R hR
  rw [←hI,←hI]
  exact orderedFKAmbientDyadicFiniteTest_integral_mono r R hR K hK g hg q hFitq A₀ hA₀ hAmon

end TFIMCKG
