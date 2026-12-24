module
public import TFIMCKG.OrderedFKAmbientFreeTraceLaw
public import TFIMCKG.OrderedFiniteFKTraceRegistration
public import TFIMCKG.OrderedFreeRationalPhaseExistence

/-! Register the finite canonical FREE spin cylinders on the same
normalized Poisson FK trace laws used by the signed-word limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical BigOperators Topology NNReal

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

theorem orderedFKAmbientFreeTraceLaw_allTrue_eq (R : ℕ)
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (S : Finset OrderedRationalFKPoint) (x : S→Site (2*R+1))
    (hx : ∀ i,orderedCenteredPhysicalSite R (x i)=i.val.1) :
    (orderedAmbientRationalGibbs R .free g K false).real (orderedPositiveRationalCylinder S) =
      ∫ c,orderedFKColorTrace_allTrue orderedFKFairBitLaw c
        ∂orderedFKAmbientFiniteFreeTraceLaw K (g:ℝ) hK hg S R := by
  let V := Site (2*R+1)
  let E := OrderedRectBond (2*R) (2*R)
  let s : E→V := orderedRectBondSrc
  let d : E→V := orderedRectBondDst
  let J : E→ℝ := fun _=>K
  let hJ : ∀ e,0≤J e := fun _=>hK
  let r := graphPoissonTotalIntensity (V:=V) J hJ (g:ℝ) hg.le
  let p := orderedGraphPhysicalTagMass (V:=V) J hJ (g:ℝ) hg
  let q (i : S) := i.val.2
  let Q : Finset ℝ := Finset.univ.image fun i : S=>(q i).val
  have hQ (t : ℝ) (ht : t∈Q) : t∈Set.Ico (0:ℝ) 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact (orderedFKRationalObservation S i).2.property
  have hq (i : S) : ((q i).val:ℝ)∈Q := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hr : r ≠ 0 := by
    have h := Finset.single_le_sum (s:=(Finset.univ : Finset (E⊕V)))
      (f:=graphPoissonMarkIntensity J hJ (g:ℝ) hg.le) (fun _ _=>zero_le)
      (Finset.mem_univ (.inr (Classical.choice (inferInstance : Nonempty V))))
    exact ((show 0<g from hg).trans_le h).ne'
  have he (a : E⊕V) : r*p a=graphPoissonMarkIntensity J hJ (g:ℝ) hg.le a := by
    change r * (graphPoissonMarkIntensity J hJ (g:ℝ) hg.le a / r) = _
    rw [mul_comm,div_mul_cancel₀ _ hr]
  have hs (a : E) : (r:ℝ)*(p (.inl a):ℝ)=2*K := by
    rw [←NNReal.coe_mul,he]
    rfl
  have ht (a : V) : (r:ℝ)*(p (.inr a):ℝ)=(g:ℝ) := by
    rw [←NNReal.coe_mul,he]
    rfl
  let T (w : PoissonIIDMarks ((E⊕V)×ℝ)) : OrderedFKColorTrace S :=
    (fun i j=>markedCircleQueries s d Q w (x i,⟨(q i).val,hq i⟩)
       (x j,⟨(q j).val,hq j⟩),fun _=>false)
  let C := orderedFKColorTrace_allTrue (I:=S) orderedFKFairBitLaw
  rw [orderedAmbientFreePositiveCylinder_read R S x hx g K]
  change (∫ w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
    ∂orderedFreePhysicalMarkedGibbs s d g K)=_
  calc
    _ = commonPoissonFKMean (markedPoissonCircleLaw r p)
      (circleGraphMarkedClusters s d Q) (fun w=>C (T w)) :=
       orderedFreePhysical_allTrue_eq_markedFKTrace s d g hg K hK r p
         (orderedGraphPhysicalTagMass_sum J hJ (g:ℝ) hg) hs ht x q orderedFKFairBitLaw
    _ = ∫ w,C (T w) ∂orderedPhysicalFKFreeMarkLaw s d J hJ (g:ℝ) hg :=
      (orderedPhysicalFKFreeMarkLaw_integral s d J hJ (g:ℝ) hg Q hQ (fun w=>C (T w))).symm
    _ = _ := by
      have hC : Measurable C := measurable_of_countable C
      rw [orderedFKAmbientFiniteFreeTraceLaw,integral_map
        (orderedFKAmbientFiniteFreeTrace_measurable S R).aemeasurable hC.aestronglyMeasurable,
        orderedFKAmbientFreeDyadicLaw]
      change _ = ∫ z,(C ∘ orderedFKAmbientFiniteFreeTrace S R) z
        ∂(orderedPhysicalFKFreeMarkLaw s d J hJ (g:ℝ) hg).map (orderedFKAmbientDyadicReadout R)
      rw [integral_map (orderedFKAmbientDyadicReadout_measurable R).aemeasurable
        (hC.comp (orderedFKAmbientFiniteFreeTrace_measurable S R)).aestronglyMeasurable]
      apply integral_congr_ae
      have hObs (i j : S) :=
        orderedFKAmbientInsideConnection_native_ae R K (g:ℝ) hK hg
          (orderedFKRationalObservation S i) (orderedFKRationalObservation S j)
          (x i) (x j) (hx i) (hx j) Q hQ (hq i) (hq j)
      filter_upwards [ae_all_iff.mpr (fun i=>ae_all_iff.mpr (hObs i))] with w hw
      apply congrArg C
      apply Prod.ext
      swap
      · rfl
      funext i j
      have h := hw i j
      change markedCircleQueries s d Q w (x i,⟨(q i).val,hq i⟩)
        (x j,⟨(q j).val,hq j⟩) =
        (if orderedFKAmbientDyadicReadout R w∈orderedFKAmbientInsideConnection R
          (orderedFKRationalObservation S i) (orderedFKRationalObservation S j) then true else false)
      unfold markedCircleQueries
      by_cases H : orderedFKAmbientDyadicReadout R w∈orderedFKAmbientInsideConnection R
        (orderedFKRationalObservation S i) (orderedFKRationalObservation S j)
      · rw [if_pos H]
        exact decide_eq_true (h.mp H)
      · rw [if_neg H]
        exact decide_eq_false (fun hn=>H (h.mpr hn))

theorem orderedFKAmbientFreeTraceLaw_registered
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K) :
    OrderedFKFiniteTraceRegistration (fun R=>orderedAmbientRationalGibbs R .free g K false)
      orderedFKFairBitLaw (orderedFKAmbientFiniteFreeTraceLaw K (g:ℝ) hK hg) := by
  refine ⟨orderedFKAmbientFiniteFreeTraceLaw_probability K (g:ℝ) hK hg,?_⟩
  intro S
  filter_upwards [orderedFiniteObservationSites_eventual S] with R hR
  have hSites (i : S) : ∃ x : Site (2*R+1),orderedCenteredPhysicalSite R x=i.val.1 := by
    change i.val.1 ∈ Set.range (orderedCenteredPhysicalSite R)
    rw [orderedCenteredPhysicalSite_range R]
    exact hR i
  exact orderedFKAmbientFreeTraceLaw_allTrue_eq R g hg K hK S
    (fun i=>Classical.choose (hSites i)) (fun i=>Classical.choose_spec (hSites i))

end TFIMCKG
