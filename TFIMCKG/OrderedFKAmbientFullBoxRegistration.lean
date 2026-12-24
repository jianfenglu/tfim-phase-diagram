module
public import TFIMCKG.OrderedFKFinitePartitionWord
public import TFIMCKG.OrderedFKWindowJointAmbientLimit

/-! Actual free-law registration of full-box finite partition words.
The upper bound compares each same-box finite probability with the
limit law through its finite dyadic tests. The lower bound uses only
fixed-window approximation. No growing-window uniform estimate is
required or asserted. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology NNReal ENNReal

variable {I V E : Type}

theorem orderedFKAmbientWindowJoint_sameBox_domination
    [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]
    (R : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (s d : E→V) (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    (f : E⊕V→OrderedFKAmbientTag) (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (hFit : ∀ a,∃ z,orderedFKCenteredTag R z=f a)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun U=>orderedFKAmbientFreeDyadicLaw U K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ : Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C) :
    (orderedFKAmbientFreeDyadicLaw R K hK g hg).real (orderedFKWindowCodeEvent s d Q S A f)≤
      (μ : Measure OrderedFKAmbientDyadicCode).real (orderedFKWindowCodeEvent s d Q S A f) := by
  let ν := orderedFKAmbientFreeDyadicLaw R K hK g hg
  letI : IsProbabilityMeasure ν := orderedFKAmbientFreeDyadicLaw_isProbability R K hK g hg
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  let c := (orderedFKWindowBadMeshConstant r (orderedFKWindowTagSet f) (Q.card+2)).toReal
  have hSep := orderedFKWindowQueryCells_query_separated_eventually Q hQ
  have hErr : Tendsto (fun n : ℕ=>c*((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    have hP : Tendsto (fun n : ℕ=>((2:ℝ)⁻¹)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [inv_pow,mul_zero] using hP.const_mul c
  have hLim (η : Measure OrderedFKAmbientDyadicCode) [IsFiniteMeasure η]
      (hM : OrderedFKDyadicFirstTwoMoments orderedFKAmbientIsDeath η r)
      (hS : ∀ᵐ C ∂η,OrderedFKAmbientSimpleDecoded C) :
      Tendsto (fun n=>η.real (orderedFKWindowCodeGridEvent s d Q S A f n)) atTop
        (𝓝 (η.real (orderedFKWindowCodeEvent s d Q S A f))) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hSep,(tendsto_order.mp hErr).2 ε hε] with n hn he
    rw [Real.dist_eq,abs_sub_comm]
    exact (orderedFKWindowJoint_code_probability_error s d Q hQ S A f hf η r hM hS
      n hn.1 hn.2).trans_lt he
  refine le_of_tendsto_of_tendsto'
    (hLim ν (orderedFKAmbientFreeDyadic_finite_firstTwoMoments R K g hK hg)
      (orderedFKAmbientFiniteSimpleDecoded_ae R K g hK hg))
    (hLim μ (orderedFKAmbientFreeDyadic_limit_firstTwoMoments K g hK hg μ hμ) hSupp) ?_
  intro n
  exact orderedFKAmbientWindowJoint_dyadic_domination R K hK g hg μ hμ f hFit s d Q S A n

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

private theorem orderedFKAmbientInsideJoint_empty_of_not_fits (R : ℕ) (S : Finset I)
    (p q : I→OrderedContinuumFKPoint)
    (h : ¬∀ i : S,(∃ x : Site (2*R+1),orderedCenteredPhysicalSite R x=(p i.val).1) ∧
      (∃ y : Site (2*R+1),orderedCenteredPhysicalSite R y=(q i.val).1)) :
    orderedFKAmbientInsideJoint R S p q=∅ := by
  ext C
  constructor
  · intro hC
    exact (h (fun i=>by
      obtain ⟨x,y,hx,hy,_⟩ := hC i.val i.property
      exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩)).elim
  · simp

theorem orderedFKAmbientInsideJoint_fullBox_tendsto
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ : Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (S : Finset I) (p q : I→OrderedContinuumFKPoint) :
    Tendsto (fun R=>(orderedFKAmbientFreeDyadicLaw R K hK g hg).real (orderedFKAmbientInsideJoint R S p q))
      atTop (𝓝 ((μ : Measure OrderedFKAmbientDyadicCode).real (orderedFKAmbientReachedJoint S p q))) := by
  let ν (R : ℕ) := orderedFKAmbientFreeDyadicLaw R K hK g hg
  letI : ∀ R,IsProbabilityMeasure (ν R) := fun R=>orderedFKAmbientFreeDyadicLaw_isProbability R K hK g hg
  have hWindow (R : ℕ) :
      Tendsto (fun U=>(ν U).real (orderedFKAmbientInsideJoint R S p q)) atTop
        (𝓝 ((μ : Measure OrderedFKAmbientDyadicCode).real (orderedFKAmbientInsideJoint R S p q))) ∧
      (ν R).real (orderedFKAmbientInsideJoint R S p q)≤
        (μ : Measure OrderedFKAmbientDyadicCode).real (orderedFKAmbientInsideJoint R S p q) := by
    by_cases h : ∀ i : S,(∃ x : Site (2*R+1),orderedCenteredPhysicalSite R x=(p i.val).1) ∧
      (∃ y : Site (2*R+1),orderedCenteredPhysicalSite R y=(q i.val).1)
    · let x (i : S) := Classical.choose (h i).1
      let y (i : S) := Classical.choose (h i).2
      have hx (i : S) : orderedCenteredPhysicalSite R (x i)=(p i.val).1 := Classical.choose_spec (h i).1
      have hy (i : S) : orderedCenteredPhysicalSite R (y i)=(q i.val).1 := Classical.choose_spec (h i).2
      let Q := orderedFKWindowPairClockSet S p q
      let F := orderedFKAmbientWindowPairAtom R S p q x y
      let f := orderedFKCenteredTag R
      have hf (a : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)) :
          orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a := by cases a <;> rfl
      have hQ := orderedFKWindowPairClockSet_support S p q
      have he : orderedFKAmbientInsideJoint R S p q=
          orderedFKWindowCodeEvent orderedRectBondSrc orderedRectBondDst Q (Finset.univ : Finset S) F f :=
        orderedFKAmbientInsideJoint_eq_windowEvent R S p q x y hx hy
      rw [he]
      exact ⟨orderedFKWindowJoint_ambient_tendsto K g hK hg orderedRectBondSrc orderedRectBondDst
          Q hQ _ F f hf μ hμ hSupp,
        orderedFKAmbientWindowJoint_sameBox_domination R K g hK hg orderedRectBondSrc orderedRectBondDst
          Q hQ _ F f hf (fun a=>⟨a,rfl⟩) μ hμ hSupp⟩
    · rw [orderedFKAmbientInsideJoint_empty_of_not_fits R S p q h]
      simpa only [measureReal_empty] using And.intro
        (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0)) (le_refl (0:ℝ))
  exact orderedFKAmbientInsideJoint_fullBox_squeeze S p q ν μ
    (fun R=>(hWindow R).1) (Eventually.of_forall fun R=>(hWindow R).2)

theorem orderedFKAmbientFinitePartitionWord_tendsto
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ : Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (p q : I→OrderedContinuumFKPoint) (S : Finset I) (b : I→Bool) :
    Tendsto (fun R=>(orderedFKAmbientFreeDyadicLaw R K hK g hg).real (orderedFKPartitionWord
      (fun i=>orderedFKAmbientInsideConnection R (p i) (q i)) S b)) atTop
      (𝓝 ((μ : Measure OrderedFKAmbientDyadicCode).real (orderedFKPartitionWord
        (fun i=>orderedContinuumFKReached orderedFKAmbientInsideConnection (p i) (q i)) S b))) := by
  let ν (R : ℕ) := orderedFKAmbientFreeDyadicLaw R K hK g hg
  letI : ∀ R,IsProbabilityMeasure (ν R) := fun R=>orderedFKAmbientFreeDyadicLaw_isProbability R K hK g hg
  exact orderedFKAmbientPartitionWord_fullBox_tendsto ν μ p q
    (fun P=>orderedFKAmbientInsideJoint_fullBox_tendsto K g hK hg μ hμ hSupp P p q) S b

/-- One and the same literal infinite free code law works for every
finite index family and every prescribed connectivity word. -/
theorem orderedFKAmbientFreeFullBoxRegistration_exists
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) :
    ∃ μ : ProbabilityMeasure OrderedFKAmbientDyadicCode,
      OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ ∧
      (∀ᵐ C ∂(μ : Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C) ∧
      ∀ (I : Type) (p q : I→OrderedContinuumFKPoint) (S : Finset I) (b : I→Bool),
        Tendsto (fun R=>(orderedFKAmbientFreeDyadicLaw R K hK g hg).real (orderedFKPartitionWord
          (fun i=>orderedFKAmbientInsideConnection R (p i) (q i)) S b)) atTop
          (𝓝 ((μ : Measure OrderedFKAmbientDyadicCode).real (orderedFKPartitionWord
            (fun i=>orderedContinuumFKReached orderedFKAmbientInsideConnection (p i) (q i)) S b))) := by
  obtain ⟨μ,hμ,hS⟩ := orderedFKAmbientFreeDyadic_simpleDecoded_exists K g hK hg
  exact ⟨μ,hμ,hS,fun _ p q S b=>orderedFKAmbientFinitePartitionWord_tendsto K g hK hg μ hμ hS p q S b⟩

end TFIMCKG
