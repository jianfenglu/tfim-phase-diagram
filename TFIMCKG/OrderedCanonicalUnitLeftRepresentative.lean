module
public import TFIMCKG.OrderedRationalLocalLeftCriterion
public import TFIMCKG.OrderedRationalCircleSeam

/-! A coordinate-measurable canonical left representative on the unit
period. Outside [0,1] its value is irrelevant and set to the initial bit.
This supplies left neighborhoods, all-rational equality and seam return;
it is not a proof of a globally finite-discontinuity real path law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical NNReal NNRat Topology

def orderedCanonicalUnitLeftPath (X : OrderedGlobalRationalPath) (z : ℤ×ℤ) (t : ℝ) : Bool :=
  if h : t∈Icc (0:ℝ) 1 then orderedWorldlineDecode X z ⟨t,h⟩
  else X (z,orderedWorldlineZeroRational)

theorem orderedCanonicalUnitLeftPath_measurable (z : ℤ×ℤ) (t : ℝ) :
    Measurable (fun X : OrderedGlobalRationalPath=>orderedCanonicalUnitLeftPath X z t) := by
  by_cases h : t∈Icc (0:ℝ) 1
  · simpa only [orderedCanonicalUnitLeftPath,dite_eq_left h] using
      (orderedWorldlineDecode_measurable z ⟨t,h⟩)
  · simpa only [orderedCanonicalUnitLeftPath,dite_eq_right h] using
      (measurable_pi_apply (z,orderedWorldlineZeroRational) :
        Measurable (fun X : OrderedGlobalRationalPath=>X (z,orderedWorldlineZeroRational)))

private theorem orderedWorldlineDecode_of_constant_left (X : OrderedGlobalRationalPath) (z : ℤ×ℤ)
    (t : OrderedUnitWorldlineTime) (ht : 0<t.val) (a : ℝ) (ha₀ : 0≤a) (ha : a<t.val)
    (b : Bool)
    (hLeft : ∀ p : OrderedWorldlineRationalTime,a<(p.val:ℝ) → (p.val:ℝ)<t.val → X (z,p)=b) :
    orderedWorldlineDecode X z t=b := by
  have hTest : (∃ q : OrderedWorldlineRationalTime,(q.val:ℝ)<t.val ∧
      ∀ p : OrderedWorldlineRationalTime,(q.val:ℝ)<(p.val:ℝ) → (p.val:ℝ)<t.val →
        X (z,p)=true) ↔ b=true := by
    constructor
    · rintro ⟨q,hq,hQ⟩
      have hmax0 : 0≤max a (q.val:ℝ) := ha₀.trans (le_max_left _ _)
      obtain ⟨p,hp,hpt⟩ := orderedWorldline_exists_rational_between t.2.2 hmax0 (max_lt ha hq)
      have hpa := (le_max_left a (q.val:ℝ)).trans_lt hp
      have hpq := (le_max_right a (q.val:ℝ)).trans_lt hp
      exact (hLeft p hpa hpt).symm.trans (hQ p hpq hpt)
    · intro hb
      obtain ⟨q,hq,hqt⟩ := orderedWorldline_exists_rational_between t.2.2 ha₀ ha
      exact ⟨q,hqt,fun p hp hpt=>(hLeft p (hq.trans hp) hpt).trans hb⟩
  unfold orderedWorldlineDecode
  rw [if_neg ht.ne',hTest]
  cases b <;> simp

theorem orderedCanonicalUnitLeftPath_leftRegular (X : OrderedGlobalRationalPath) (z : ℤ×ℤ)
    (hVar : orderedRationalVariationBounded (orderedGlobalRationalRod z X)) :
    OrderedWorldlineLeftRegular (orderedCanonicalUnitLeftPath X z) := by
  intro t ht
  obtain ⟨a,ha₀,ha,hLeft⟩ :=
    orderedRationalVariation_leftLocallyConstant (orderedGlobalRationalRod z X) hVar t.val ht
  obtain ⟨q,hqa,hqt⟩ := orderedWorldline_exists_rational_between t.2.2 ha₀ ha
  let b := X (z,q)
  have hConst : ∀ p : OrderedWorldlineRationalTime,a<(p.val:ℝ) → (p.val:ℝ)<t.val → X (z,p)=b :=
    fun p hp hpt=>hLeft p q hp hpt hqa hqt
  have hDecodeT := orderedWorldlineDecode_of_constant_left X z t ht a ha₀ ha b hConst
  refine ⟨a,ha,?_⟩
  intro u hu hut
  have hu₀ : 0<u := ha₀.trans_lt hu
  have hU : u∈Icc (0:ℝ) 1 := ⟨hu₀.le,hut.trans t.2.2⟩
  have hDecodeU := orderedWorldlineDecode_of_constant_left X z ⟨u,hU⟩ hu₀ a ha₀ hu b
    (fun p hp hpu=>hConst p hp (hpu.trans_le hut))
  simpa only [orderedCanonicalUnitLeftPath,dite_eq_left hU,dite_eq_left t.2] using
    hDecodeU.trans hDecodeT.symm

theorem orderedLimit_seamLocalLeft_correct_ae (z : ℤ×ℤ) (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    ∀ᵐ X ∂μ,∃ a : ℝ,0≤a ∧ a<1 ∧ ∀ p : OrderedWorldlineRationalTime,
      a<(p.val:ℝ) → X (z,p)=X (z,orderedWorldlineZeroRational) := by
  obtain ⟨q,hq,hEq⟩ := orderedLimit_exists_geometricSeamSequence z wall pad g K μ hConv
  filter_upwards [orderedLimit_rationalVariation_ae z wall pad g K μ hConv,hEq] with X hVar hX
  obtain ⟨a,ha₀,ha,hLeft⟩ :=
    orderedRationalVariation_leftLocallyConstant (orderedGlobalRationalRod z X) hVar 1 (by norm_num)
  have hPow : Tendsto (fun n : ℕ=>(1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn,he⟩ := ((hPow.eventually_lt_const (sub_pos.mpr ha)).and hX).exists
  have hna : a<((q n).val:ℝ) := by linarith [(hq n).2]
  have hnb : ((q n).val:ℝ)<1 := sub_pos.mp (hq n).1
  refine ⟨a,ha₀,ha,?_⟩
  exact fun p hp=>(hLeft p (q n) hp (by exact_mod_cast p.property) hna hnb).trans he

theorem orderedLimit_canonicalUnitLeftPath_recovers_rationals_ae (z : ℤ×ℤ) (wall : OrderedBoxWall)
    (pad : Bool) (g : ℝ≥0) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    ∀ᵐ X ∂μ,∀ q : OrderedWorldlineRationalTime,
      orderedCanonicalUnitLeftPath X z (q.val:ℝ)=X (z,q) := by
  let _ : Countable OrderedWorldlineRationalTime := Function.Injective.countable
    (f:=fun q : OrderedWorldlineRationalTime=>(q.val:ℚ)) (fun _ _ h=>Subtype.ext (Subtype.ext h))
  apply ae_all_iff.mpr
  intro q
  have hq : (q.val:ℝ)∈Icc (0:ℝ) 1 := ⟨by exact_mod_cast (show (0:ℚ≥0)≤q.val from zero_le),
    by exact_mod_cast q.property.le⟩
  by_cases hz : (q.val:ℝ)=0
  · have hEq : q=orderedWorldlineZeroRational := by
      apply Subtype.ext
      change q.val=0
      exact_mod_cast hz
    exact ae_of_all _ (fun X=>by
      rw [orderedCanonicalUnitLeftPath,dite_eq_left hq,orderedWorldlineDecode,if_pos hz,hEq])
  · have hp : 0<(q.val:ℝ) := lt_of_le_of_ne hq.1 (Ne.symm hz)
    filter_upwards [orderedLimit_rationalLocalLeft_correct_ae z wall pad g K q hp μ hConv] with X hX
    obtain ⟨a,ha₀,ha,hLocal⟩ := hX
    rw [orderedCanonicalUnitLeftPath,dite_eq_left hq]
    exact orderedWorldlineDecode_of_constant_left X z ⟨(q.val:ℝ),hq⟩ hp a ha₀ ha (X (z,q)) hLocal

theorem orderedLimit_canonicalUnitLeftPath_seam_ae (z : ℤ×ℤ) (wall : OrderedBoxWall)
    (pad : Bool) (g : ℝ≥0) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    ∀ᵐ X ∂μ,orderedCanonicalUnitLeftPath X z 1=orderedCanonicalUnitLeftPath X z 0 := by
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  filter_upwards [orderedLimit_seamLocalLeft_correct_ae z wall pad g K μ hConv] with X hX
  obtain ⟨a,ha₀,ha,hLocal⟩ := hX
  simp only [orderedCanonicalUnitLeftPath,dite_eq_left h1,dite_eq_left h0]
  have hZ : orderedWorldlineDecode X z ⟨0,h0⟩=X (z,orderedWorldlineZeroRational) := by
    simp [orderedWorldlineDecode]
  rw [hZ]
  exact orderedWorldlineDecode_of_constant_left X z ⟨1,h1⟩ (by norm_num) a ha₀ ha _
    (fun p hp _=>hLocal p hp)

theorem orderedLimit_canonicalUnitLeftPath_ae (wall : OrderedBoxWall)
    (pad : Bool) (g : ℝ≥0) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    ∀ᵐ X ∂μ,∀ z : ℤ×ℤ,
      OrderedWorldlineLeftRegular (orderedCanonicalUnitLeftPath X z) ∧
      (∀ q : OrderedWorldlineRationalTime,orderedCanonicalUnitLeftPath X z (q.val:ℝ)=X (z,q)) ∧
      orderedCanonicalUnitLeftPath X z 1=orderedCanonicalUnitLeftPath X z 0 := by
  apply ae_all_iff.mpr
  intro z
  filter_upwards [orderedLimit_rationalVariation_ae z wall pad g K μ hConv,
    orderedLimit_canonicalUnitLeftPath_recovers_rationals_ae z wall pad g K μ hConv,
    orderedLimit_canonicalUnitLeftPath_seam_ae z wall pad g K μ hConv] with X hVar hQ hSeam
  exact ⟨orderedCanonicalUnitLeftPath_leftRegular X z hVar,hQ,hSeam⟩

end TFIMCKG
