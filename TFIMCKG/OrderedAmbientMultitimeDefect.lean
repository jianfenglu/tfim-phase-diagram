module
public import TFIMCKG.OrderedAmbientGridExpectation

/-! Uniform finite-box bounds pass to the actual proposed limiting
path law using only finite multitime convergence. There is no limiting
first moment or new thermodynamic existence assumption. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology BigOperators

theorem orderedPhysicalSite_eventually_strictly_interior (z : ℤ×ℤ) :
    ∀ᶠ R in atTop, ∃ x : Site (2*R+1),
      0<R ∧ ¬criticalBoxBoundary R x ∧ orderedCenteredPhysicalSite R x=z := by
  have hab (x : ℤ) : -(x.natAbs:ℤ)≤x ∧ x≤(x.natAbs:ℤ) := by
    cases x <;> simp <;> omega
  obtain ⟨h1L,h1U⟩ := hab z.1
  obtain ⟨h2L,h2U⟩ := hab z.2
  filter_upwards [eventually_ge_atTop (z.1.natAbs+z.2.natAbs+1)] with R hR
  let x : Site (2*R+1) :=
    (⟨(z.1+(R:ℤ)).toNat,by omega⟩,⟨(z.2+(R:ℤ)).toNat,by omega⟩)
  have hx : (x.1.val:ℤ)=z.1+(R:ℤ) := Int.toNat_of_nonneg (by omega)
  have hy : (x.2.val:ℤ)=z.2+(R:ℤ) := Int.toNat_of_nonneg (by omega)
  refine ⟨x,by omega,?_,?_⟩
  · unfold criticalBoxBoundary
    omega
  · apply Prod.ext
    · change (x.1.val:ℤ)-(R:ℤ)=z.1
      omega
    · change (x.2.val:ℤ)-(R:ℤ)=z.2
      omega

theorem orderedAmbientGridGap_eventual (z : ℤ×ℤ) (wall : OrderedBoxWall)
    (pad : Bool) (g : ℝ≥0) (K : ℝ) (M L : ℕ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)] :
    ∀ᶠ R in atTop,
    (∫ X,orderedRodGridGap M L (orderedGlobalRationalRod z X) ∂orderedAmbientRationalGibbs R wall g K pad)≤
      Real.exp (8*|K|+2*(g:ℝ))*(2*(1/((M:ℝ)+1)+1/((L:ℝ)+1))) := by
  filter_upwards [orderedPhysicalSite_eventually_strictly_interior z] with R H
  obtain ⟨x,hR,hx,rfl⟩ := H
  exact orderedAmbientRodGridGap_expectation x hR hx wall pad g K M L

theorem orderedAmbientGridDefect_eventual (z : ℤ×ℤ) (wall : OrderedBoxWall)
    (pad : Bool) (g : ℝ≥0) (K : ℝ) (M : ℕ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)] :
    ∀ᶠ R in atTop,
    (∫ X,orderedRodGridDefect M (orderedGlobalRationalRod z X) ∂orderedAmbientRationalGibbs R wall g K pad)≤
      Real.exp (8*|K|+2*(g:ℝ))*(2/((M:ℝ)+1)) := by
  filter_upwards [orderedPhysicalSite_eventually_strictly_interior z] with R H
  obtain ⟨x,hR,hx,rfl⟩ := H
  exact orderedAmbientRodGridDefect_expectation x hR hx wall pad g K M

variable {Ω : Type} [MeasurableSpace Ω]

theorem orderedRationalPathReadout_measurable (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hm : ∀ x (t : OrderedUnitWorldlineTime),Measurable (fun w=>P w x t.val)) :
    Measurable (fun w=>orderedWorldlineRationalRead (P w)) := by
  apply Measurable.of_eval
  intro q
  exact hm q.1 ⟨(q.2.val:ℝ),by
    constructor
    · exact_mod_cast (show (0:ℚ≥0)≤q.2.val from zero_le)
    · exact_mod_cast q.2.property.le⟩

theorem orderedRodGridDefect_limit_expectation (z : ℤ×ℤ)
    (wall : OrderedBoxWall) (pad : Bool) (g : ℝ≥0) (K : ℝ) (M : ℕ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hRead : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R wall g K pad)
      (μ.map (fun w=>orderedWorldlineRationalRead (P w)))) :
    (∫ X,orderedRodGridDefect M (orderedGlobalRationalRod z X)
      ∂μ.map (fun w=>orderedWorldlineRationalRead (P w)))≤
      Real.exp (8*|K|+2*(g:ℝ))*(2/((M:ℝ)+1)) := by
  let read : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
  let G (L : ℕ) := orderedRodGridGap M L∘orderedGlobalRationalRod z
  let D := orderedRodGridDefect M∘orderedGlobalRationalRod z
  have hG (L : ℕ) : OrderedFiniteRationalObservable (G L) :=
    orderedFiniteRationalObservable_of_queries
      (Sum.elim (fun i : Fin (M+1)=>(z,orderedRationalMeshTime M i))
        (fun i : Fin (L+1)=>(z,orderedRationalMeshTime L i)))
      (fun v=>∫t,|spin (v (.inl (halfOpenCircleCell M t)))-
        spin (v (.inr (halfOpenCircleCell L t)))| ∂halfOpenCircleVolume)
  let S := Real.exp (8*|K|+2*(g:ℝ))
  have hF (L : ℕ) : (∫ X,G L X ∂μ.map read)≤S*(2*(1/((M:ℝ)+1)+1/((L:ℝ)+1))) := by
    obtain ⟨I,F,hF⟩ := hG L
    have h := hConv I F
    rw [←hF] at h
    exact le_of_tendsto h (orderedAmbientGridGap_eventual z wall pad g K M L)
  have hDCT : Tendsto (fun L=>∫w,G L (read w) ∂μ) atTop (𝓝 (∫w,D (read w) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>2)
    · exact Eventually.of_forall (fun L=>((orderedFiniteRationalObservable_measurable (hG L)).comp hRead).aestronglyMeasurable)
    · exact Eventually.of_forall (fun L=>ae_of_all _ (fun w=>by
        change ‖orderedRodGridGap M L (orderedGlobalRationalRod z (read w))‖≤2
        rw [Real.norm_eq_abs,abs_of_nonneg (orderedRodGridGap_nonneg M L _)]
        exact orderedRodGridGap_le_two M L _))
    · exact integrable_const 2
    · filter_upwards [hSupport z] with w hw
      have he := orderedRodGridDefect_read M (P w z) hw
      change Tendsto (fun L=>orderedRodGridGap M L (fun q=>P w z (q.val:ℝ))) atTop
        (𝓝 (orderedRodGridDefect M (fun q=>P w z (q.val:ℝ))))
      rw [he]
      exact orderedRodGridGap_tendsto M (P w z) hw
  have hD : Measurable D := (orderedRodGridDefect_measurable M).comp (orderedGlobalRationalRod_measurable z)
  have hF' (L : ℕ) : (∫ w,G L (read w) ∂μ)≤S*(2*(1/((M:ℝ)+1)+1/((L:ℝ)+1))) := by
    rw [←integral_map hRead.aemeasurable
      (orderedFiniteRationalObservable_measurable (hG L)).aestronglyMeasurable]
    exact hF L
  have hRate : Tendsto (fun L : ℕ=>S*(2*(1/((M:ℝ)+1)+1/((L:ℝ)+1)))) atTop
      (𝓝 (S*(2/((M:ℝ)+1)))) := by
    simpa only [add_zero,mul_one_div] using
      (((tendsto_const_nhds (x:=1/((M:ℝ)+1))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))).const_mul 2).const_mul S
  change (∫ X,D X ∂μ.map read)≤_
  rw [integral_map hRead.aemeasurable hD.aestronglyMeasurable]
  exact le_of_tendsto_of_tendsto' hDCT hRate hF'

end TFIMCKG
