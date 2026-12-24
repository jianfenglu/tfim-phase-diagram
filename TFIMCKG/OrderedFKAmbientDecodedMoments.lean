module
public import TFIMCKG.OrderedFKAmbientOccupancyLimit
public import TFIMCKG.OrderedFKDyadicDecodedFiniteness

/-! Register the exact ambient NK cell estimates in the shared
dyadic decoder. Only raw continuum mark probabilities enter here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal

theorem orderedFKAmbientDyadicTagRate_nonneg (K g : ℝ) (hK : 0≤K) (hg : 0≤g)
    (a : OrderedFKAmbientTag) : 0≤orderedFKAmbientDyadicTagRate K g a := by
  unfold orderedFKAmbientDyadicTagRate
  split
  · exact mul_nonneg (by norm_num) hg
  · exact mul_nonneg (by norm_num) hK

def orderedFKAmbientDyadicNNRate (K g : ℝ) (hK : 0≤K) (hg : 0≤g)
    (a : OrderedFKAmbientTag) : ℝ≥0 :=
  ⟨orderedFKAmbientDyadicTagRate K g a,orderedFKAmbientDyadicTagRate_nonneg K g hK hg a⟩

theorem orderedFKDyadicMassWidth_ne_top (n : ℕ) : orderedFKDyadicMassWidth n≠⊤ := by
  unfold orderedFKDyadicMassWidth
  exact ENNReal.pow_ne_top (by simp) 

theorem orderedFKDyadicMassWidth_toReal (n : ℕ) :
    (orderedFKDyadicMassWidth n).toReal=((2:ℝ)^n)⁻¹ := by
  simp [orderedFKDyadicMassWidth,ENNReal.toReal_pow,ENNReal.toReal_inv,inv_pow]

theorem orderedFKDyadic_sameLevel_differentCells {Γ : Type} (a b : Γ) (n i j : ℕ)
    (h : (a,i)≠(b,j)) :
    a≠b ∨ orderedFKDyadicCutsApart (a,n,i) (b,n,j) := by
  by_cases hab : a=b
  · right
    have hij : i≠j := fun he=>h (Prod.ext hab he)
    rcases lt_or_gt_of_ne hij with hl|hl
    · left
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hl
    · right
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hl
  · exact Or.inl hab

theorem orderedFKAmbientFreeDyadic_limit_firstTwoMoments (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : Measure OrderedFKAmbientDyadicCode) [IsFiniteMeasure μ]
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ) :
    OrderedFKDyadicFirstTwoMoments orderedFKAmbientIsDeath μ
      (orderedFKAmbientDyadicNNRate K g hK hg.le) := by
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  have hr (a : OrderedFKAmbientTag) : ((r a:ℝ≥0∞).toReal)=orderedFKAmbientDyadicTagRate K g a := by
    rfl
  constructor
  · intro a n i
    have hB : (r a:ℝ≥0∞)*orderedFKDyadicMassWidth n≠⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (orderedFKDyadicMassWidth_ne_top n)
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) hB).1
    rw [ENNReal.toReal_mul,hr,orderedFKDyadicMassWidth_toReal]
    exact orderedFKAmbientFreeDyadic_limit_occupancy_le μ hμ (a,n,i)
  · intro a b n i j hij
    have hₙ := orderedFKDyadicMassWidth_ne_top n
    have hB : (r a:ℝ≥0∞)*r b*orderedFKDyadicMassWidth n*orderedFKDyadicMassWidth n≠⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hₙ) hₙ
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) hB).1
    simp only [ENNReal.toReal_mul,hr,orderedFKDyadicMassWidth_toReal]
    have h := orderedFKAmbientFreeDyadic_limit_occupancy_pair_le μ hμ (a,n,i) (b,n,j)
      (orderedFKDyadic_sameLevel_differentCells a b n i j hij)
    unfold orderedFKAmbientDyadicLocalBound at h
    exact h.trans_eq (by ring)

end TFIMCKG
