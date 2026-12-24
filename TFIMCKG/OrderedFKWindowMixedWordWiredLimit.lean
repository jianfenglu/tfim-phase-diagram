module
public import TFIMCKG.OrderedFKWindowMixedWord

/-! Finite joint law convergence for any mixed timed-pair/timed-wall
test in a fixed physical window, including arbitrary Boolean readout. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology BigOperators ENNReal NNReal

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
  [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]

omit [Fintype I] in
theorem orderedFKWindowMixedWord_code_probability_error (s d : E→V) (Q : Finset ℝ)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (A : I→OrderedFKWindowMixedAtom V E Q) (B : Set (I→Bool))
    (f : E⊕V→OrderedFKAmbientTag) (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (μ : Measure OrderedFKAmbientDyadicCode) [IsFiniteMeasure μ]
    (r : OrderedFKAmbientTag→ℝ≥0) (hM : OrderedFKDyadicFirstTwoMoments orderedFKAmbientIsDeath μ r)
    (hS : ∀ᵐ C ∂μ,OrderedFKAmbientSimpleDecoded C) (n : ℕ)
    (hSep : Set.InjOn (halfOpenCircleCell (orderedFKDyadicMeshSize n)) (Q:Set ℝ))
    (hLast : ∀ q∈Q,halfOpenCircleCell (orderedFKDyadicMeshSize n) q<Fin.last (orderedFKDyadicMeshSize n)) :
    |μ.real (orderedFKEventWordSet (fun i=>orderedFKWindowMixedAtom_event s d Q f (A i)) B)-μ.real (orderedFKEventWordSet (fun i=>orderedFKWindowMixedAtom_grid s d Q f (A i) n) B)|≤
      (orderedFKWindowBadMeshConstant r (orderedFKWindowTagSet f) (Q.card+2)).toReal * ((2:ℝ)^n)⁻¹ := by
  let T := orderedFKWindowTagSet f
  let D := orderedFKWindowQueryCells Q n
  let W := orderedFKWindowBadMesh orderedFKAmbientIsDeath T D n
  let Awhole := orderedFKEventWordSet (fun i=>orderedFKWindowMixedAtom_event s d Q f (A i)) B
  let Agrid := orderedFKEventWordSet (fun i=>orderedFKWindowMixedAtom_grid s d Q f (A i) n) B
  have ha : Awhole ≤ᵐ[μ] Agrid ∪ W := by
    filter_upwards [hS] with C hc h
    by_cases hW : C∈W
    · exact Or.inr hW
    · exact Or.inl ((orderedFKWindowMixedWord_goodMesh s d Q hQ f hf A B n C hc hSep hLast hW).2 h)
  have hb : Agrid ≤ᵐ[μ] Awhole ∪ W := by
    filter_upwards [hS] with C hc h
    by_cases hW : C∈W
    · exact Or.inr hW
    · exact Or.inl ((orderedFKWindowMixedWord_goodMesh s d Q hQ f hf A B n C hc hSep hLast hW).1 h)
  have hle₁ : μ.real Awhole≤μ.real Agrid+μ.real W :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ha)).trans (measureReal_union_le _ _)
  have hle₂ : μ.real Agrid≤μ.real Awhole+μ.real W :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hb)).trans (measureReal_union_le _ _)
  have hW : μ.real W≤(orderedFKWindowBadMeshConstant r T (Q.card+2)).toReal * ((2:ℝ)^n)⁻¹ := by
    have h := orderedFKWindowBadMesh_measure_le orderedFKAmbientIsDeath μ r hM T D n (Q.card+2)
      (orderedFKWindowQueryCells_card_le Q n)
    have ht := ENNReal.mul_ne_top (orderedFKWindowBadMeshConstant_ne_top r T (Q.card+2))
      (orderedFKDyadicMassWidth_ne_top n)
    simpa only [ENNReal.toReal_mul,orderedFKDyadicMassWidth_toReal,measureReal_def] using
      ENNReal.toReal_mono ht h
  apply (abs_le.mpr ⟨?_,?_⟩).trans hW
  · linarith only [hle₂]
  · linarith only [hle₁]

omit [Fintype I] in
theorem orderedFKWindowMixedWord_wiredAmbient_tendsto (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (s d : E→V) (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (A : I→OrderedFKWindowMixedAtom V E Q) (B : Set (I→Bool))
    (f : E⊕V→OrderedFKAmbientTag) (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg μ) :
    Tendsto (fun R=>(orderedFKAmbientWiredShellDyadicLaw R K hK g hg).real
      (orderedFKEventWordSet (fun i=>orderedFKWindowMixedAtom_event s d Q f (A i)) B)) atTop
      (𝓝 ((μ : Measure OrderedFKAmbientDyadicCode).real (orderedFKEventWordSet (fun i=>orderedFKWindowMixedAtom_event s d Q f (A i)) B))) := by
  have hμ := hBG.physicalCylinderLimit
  have hSupp := ordered_BG_wiredAmbientSimpleDecoded K g hK hg μ hBG
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  let c := (orderedFKWindowBadMeshConstant r (orderedFKWindowTagSet f) (Q.card+2)).toReal
  have hGridbad := orderedFKWindowQueryCells_query_separated_eventually Q hQ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hGridbad
  let grid (j : ℕ) := orderedFKEventWordSet (fun i=>orderedFKWindowMixedAtom_grid s d Q f (A i) (N+j)) B
  let μs := fun R=>orderedFKAmbientWiredShellDyadicLaw R K hK g hg
  have hErr : Tendsto (fun j : ℕ=>c*((2:ℝ)^(N+j))⁻¹) atTop (𝓝 0) := by
    have hP : Tendsto (fun j : ℕ=>((2:ℝ)⁻¹)^j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [inv_pow,pow_add,mul_assoc,mul_comm,mul_left_comm] using (hP.const_mul (c*((2:ℝ)⁻¹)^N))
  apply orderedFK_uniform_cylinder_approximation
    (grid:=fun j R=>(μs R).real (grid j))
    (b:=fun j=>(μ : Measure OrderedFKAmbientDyadicCode).real (grid j)) hErr
  · intro j
    have hF := orderedFKWindowMixedWordGrid_finite s d Q f A B (N+j)
    have hm : MeasurableSet (grid j) := by
      let F := (grid j).indicator (1 : OrderedFKAmbientDyadicCode→ℝ)
      have hFm : Measurable F := orderedFiniteRationalObservable_measurable hF
      have he : grid j=F ⁻¹' ({1}:Set ℝ) := by
        ext C
        by_cases h : C∈grid j <;> simp [F,Set.indicator,h]
      rw [he]
      exact hFm (measurableSet_singleton _)
    have h := orderedMultitimeCylinder_finiteObservable_tendsto μs μ hμ _ hF
    simpa only [←integral_indicator_one hm,grid] using h
  · intro j
    apply Eventually.of_forall
    intro R
    have h' := hN (N+j) (by omega)
    let _ : IsProbabilityMeasure (μs R) := orderedFKAmbientWiredShellDyadicLaw_isProbability R K hK g hg
    exact orderedFKWindowMixedWord_code_probability_error s d Q hQ A B f hf (μs R) r
      (orderedFKAmbientWiredShellDyadic_finite_firstTwoMoments R K g hK hg)
      (orderedFKAmbientWiredShellFiniteSimpleDecoded_ae R K g hK hg) (N+j) h'.1 h'.2
  · intro j
    have h' := hN (N+j) (by omega)
    have h := orderedFKWindowMixedWord_code_probability_error s d Q hQ A B f hf μ r
      (orderedFKAmbientWiredShellDyadic_limit_firstTwoMoments K g hK hg μ hμ) hSupp (N+j) h'.1 h'.2
    simpa only [abs_sub_comm] using h


end TFIMCKG
