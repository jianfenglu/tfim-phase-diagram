module
public import TFIMCKG.OrderedFKWindowPointColumnStable
public import TFIMCKG.OrderedFKAmbientWiredFixedWindow

/-! Probability convergence for a prescribed timed source hitting
arbitrary complete target rods in a fixed window of the actual wired
laws. The target includes all times, not just the observed ones. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical BigOperators NNReal ENNReal Topology

variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)]

theorem orderedFKWindowPointColumn_code_probability_error (s d : E→V) (P : Set V) (Q : Finset ℝ)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (x : CircleGraphQuery V Q)
    (f : E⊕V→OrderedFKAmbientTag) (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (μ : Measure OrderedFKAmbientDyadicCode) [IsFiniteMeasure μ]
    (r : OrderedFKAmbientTag→ℝ≥0) (hM : OrderedFKDyadicFirstTwoMoments orderedFKAmbientIsDeath μ r)
    (hS : ∀ᵐ C ∂μ,OrderedFKAmbientSimpleDecoded C) (n : ℕ)
    (hSep : Set.InjOn (halfOpenCircleCell (orderedFKDyadicMeshSize n)) (Q:Set ℝ))
    (hLast : ∀ q∈Q,halfOpenCircleCell (orderedFKDyadicMeshSize n) q<Fin.last (orderedFKDyadicMeshSize n)) :
    |μ.real (orderedFKWindowPointColumnEvent s d P x.1 x.2.val f)-μ.real (orderedFKWindowPointColumnGrid s d P x.1 x.2.val f n)|≤
      (orderedFKWindowBadMeshConstant r (orderedFKWindowTagSet f) (Q.card+2)).toReal * ((2:ℝ)^n)⁻¹ := by
  let T := orderedFKWindowTagSet f
  let D := orderedFKWindowQueryCells Q n
  let W := orderedFKWindowBadMesh orderedFKAmbientIsDeath T D n
  let Awhole := orderedFKWindowPointColumnEvent s d P x.1 x.2.val f
  let Agrid := orderedFKWindowPointColumnGrid s d P x.1 x.2.val f n
  have ha : Awhole ≤ᵐ[μ] Agrid ∪ W := by
    filter_upwards [hS] with C hc h
    by_cases hW : C∈W
    · exact Or.inr hW
    · exact Or.inl ((orderedFKWindowPointColumn_dyadic_eq_eventual_on_goodMesh s d P Q hQ C hc f hf n
        hSep hLast hW x).2 h)
  have hb : Agrid ≤ᵐ[μ] Awhole ∪ W := by
    filter_upwards [hS] with C hc h
    by_cases hW : C∈W
    · exact Or.inr hW
    · exact Or.inl ((orderedFKWindowPointColumn_dyadic_eq_eventual_on_goodMesh s d P Q hQ C hc f hf n
        hSep hLast hW x).1 h)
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

theorem orderedFKWindowPointColumn_wiredAmbient_tendsto (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (s d : E→V) (P : Set V) (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (x : CircleGraphQuery V Q)
    (f : E⊕V→OrderedFKAmbientTag) (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg μ) :
    Tendsto (fun R=>(orderedFKAmbientWiredShellDyadicLaw R K hK g hg).real
      (orderedFKWindowPointColumnEvent s d P x.1 x.2.val f)) atTop
      (𝓝 ((μ : Measure OrderedFKAmbientDyadicCode).real (orderedFKWindowPointColumnEvent s d P x.1 x.2.val f))) := by
  have hμ := hBG.physicalCylinderLimit
  have hSupp := ordered_BG_wiredAmbientSimpleDecoded K g hK hg μ hBG
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  let c := (orderedFKWindowBadMeshConstant r (orderedFKWindowTagSet f) (Q.card+2)).toReal
  have hGridbad := orderedFKWindowQueryCells_query_separated_eventually Q hQ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hGridbad
  let grid (j : ℕ) := orderedFKWindowPointColumnGrid s d P x.1 x.2.val f (N+j)
  let μs := fun R=>orderedFKAmbientWiredShellDyadicLaw R K hK g hg
  have hErr : Tendsto (fun j : ℕ=>c*((2:ℝ)^(N+j))⁻¹) atTop (𝓝 0) := by
    have hP : Tendsto (fun j : ℕ=>((2:ℝ)⁻¹)^j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [inv_pow,pow_add,mul_assoc,mul_comm,mul_left_comm] using (hP.const_mul (c*((2:ℝ)⁻¹)^N))
  apply orderedFK_uniform_cylinder_approximation
    (grid:=fun j R=>(μs R).real (grid j))
    (b:=fun j=>(μ : Measure OrderedFKAmbientDyadicCode).real (grid j)) hErr
  · intro j
    have hF := orderedFKWindowPointColumnGrid_finite s d P x.1 x.2.val f (N+j)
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
    exact orderedFKWindowPointColumn_code_probability_error s d P Q hQ x f hf (μs R) r
      (orderedFKAmbientWiredShellDyadic_finite_firstTwoMoments R K g hK hg)
      (orderedFKAmbientWiredShellFiniteSimpleDecoded_ae R K g hK hg) (N+j) h'.1 h'.2
  · intro j
    have h' := hN (N+j) (by omega)
    have h := orderedFKWindowPointColumn_code_probability_error s d P Q hQ x f hf μ r
      (orderedFKAmbientWiredShellDyadic_limit_firstTwoMoments K g hK hg μ hμ) hSupp (N+j) h'.1 h'.2
    simpa only [abs_sub_comm] using h

end TFIMCKG
