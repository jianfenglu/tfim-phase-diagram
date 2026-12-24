module
public import TFIMCKG.OrderedFKAmbientDecodedMoments

/-! Exactly the same two code moment bounds hold uniformly for each
actual finite free mark probability, including arbitrary ambient tags
outside its box (they genuinely carry no marks). -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Classical ENNReal NNReal

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

theorem orderedFKAmbientDyadicReadout_absent (R : ℕ)
    (z : OrderedFKDyadicIndex OrderedFKAmbientTag)
    (h : ¬∃ q,orderedFKCenteredTag R q=z.1)
    (w : PoissonIIDMarks ((OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))×ℝ)) :
    ¬orderedFKAmbientDyadicOccupied z (orderedFKAmbientDyadicReadout R w) := by
  have hno : ¬orderedFKMarkOccupies (orderedFKCenteredTag R) w z := by
    rintro ⟨j,hj,_⟩
    exact h ⟨(w.2 j).1,hj⟩
  unfold orderedFKAmbientDyadicOccupied orderedFKAmbientDyadicReadout orderedFKDyadicOpenCode
  cases he : orderedFKAmbientIsDeath z.1 <;> simp [he,hno]

theorem orderedFKAmbientFreeDyadic_absent_occupied_null (R : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (z : OrderedFKDyadicIndex OrderedFKAmbientTag)
    (h : ¬∃ q,orderedFKCenteredTag R q=z.1) :
    orderedFKAmbientFreeDyadicLaw R K hK g hg {C|orderedFKAmbientDyadicOccupied z C}=0 := by
  rw [orderedFKAmbientFreeDyadicLaw,
    Measure.map_apply (orderedFKAmbientDyadicReadout_measurable R) (orderedFKAmbientDyadicOccupied_measurable z)]
  have he : orderedFKAmbientDyadicReadout R ⁻¹' {C|orderedFKAmbientDyadicOccupied z C}=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w
    exact orderedFKAmbientDyadicReadout_absent R z h w
  rw [he,measure_empty]

theorem orderedFKAmbientFreeDyadic_finite_firstTwoMoments (R : ℕ) (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) :
    OrderedFKDyadicFirstTwoMoments orderedFKAmbientIsDeath (orderedFKAmbientFreeDyadicLaw R K hK g hg)
      (orderedFKAmbientDyadicNNRate K g hK hg.le) := by
  let μ := orderedFKAmbientFreeDyadicLaw R K hK g hg
  let _ : IsProbabilityMeasure μ := orderedFKAmbientFreeDyadicLaw_isProbability R K hK g hg
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  have hr (a : OrderedFKAmbientTag) : ((r a:ℝ≥0∞).toReal)=orderedFKAmbientDyadicTagRate K g a := rfl
  constructor
  · intro a n i
    by_cases h : ∃ q,orderedFKCenteredTag R q=a
    · obtain ⟨q,hq⟩ := h
      have hB : (r a:ℝ≥0∞)*orderedFKDyadicMassWidth n≠⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (orderedFKDyadicMassWidth_ne_top n)
      apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) hB).1
      rw [ENNReal.toReal_mul,hr,orderedFKDyadicMassWidth_toReal]
      exact orderedFKAmbientFreeDyadic_occupancy_probability_le R K hK g hg (a,n,i) q hq
    · have hz := orderedFKAmbientFreeDyadic_absent_occupied_null R K g hK hg (a,n,i) h
      change μ {C|orderedFKAmbientDyadicOccupied (a,n,i) C}≤_
      rw [hz]
      exact zero_le
  · intro a b n i j hij
    by_cases ha : ∃ q,orderedFKCenteredTag R q=a
    · by_cases hb : ∃ q,orderedFKCenteredTag R q=b
      · obtain ⟨q,hq⟩ := ha
        obtain ⟨q',hq'⟩ := hb
        have hₙ := orderedFKDyadicMassWidth_ne_top n
        have hB : (r a:ℝ≥0∞)*r b*orderedFKDyadicMassWidth n*orderedFKDyadicMassWidth n≠⊤ :=
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hₙ) hₙ
        apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) hB).1
        simp only [ENNReal.toReal_mul,hr,orderedFKDyadicMassWidth_toReal]
        have h := orderedFKAmbientFreeDyadic_occupancy_pair_probability_le R K hK g hg (a,n,i) (b,n,j)
          (orderedFKDyadic_sameLevel_differentCells a b n i j hij) q q' hq hq'
        unfold orderedFKAmbientDyadicLocalBound at h
        exact h.trans_eq (by ring)
      · have hz := orderedFKAmbientFreeDyadic_absent_occupied_null R K g hK hg (b,n,j) hb
        have he := measure_mono (μ:=μ) (Set.inter_subset_right :
          orderedFKCodeOccupied orderedFKAmbientIsDeath a n i∩orderedFKCodeOccupied orderedFKAmbientIsDeath b n j⊆
            orderedFKCodeOccupied orderedFKAmbientIsDeath b n j)
        exact he.trans (hz.symm ▸ zero_le)
    · have hz := orderedFKAmbientFreeDyadic_absent_occupied_null R K g hK hg (a,n,i) ha
      have he := measure_mono (μ:=μ) (Set.inter_subset_left :
        orderedFKCodeOccupied orderedFKAmbientIsDeath a n i∩orderedFKCodeOccupied orderedFKAmbientIsDeath b n j⊆
          orderedFKCodeOccupied orderedFKAmbientIsDeath a n i)
      exact he.trans (hz.symm ▸ zero_le)

end TFIMCKG
