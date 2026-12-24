module
public import TFIMCKG.OrderedFKWindowJointPhysical
public import TFIMCKG.OrderedFKDyadicLocalConnectivity

/-! Eventual same-window joint query, with exact physical finite mark
readout and stability under exact local mark stabilization. This does
not exchange the spatial window and thermodynamic limits. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical BigOperators NNReal Topology

variable {V E I Γ : Type}

def orderedFKWindowJoint_eventual (s d : E→V) (Q : Finset ℝ)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    (C : OrderedFKDyadicIndex (E⊕V)→Bool) : Prop :=
  ∀ᶠ n in atTop,orderedFKWindowJoint_dyadic s d Q S A C n

theorem orderedFKWindowJoint_eventual_mono (s d : E→V) (Q : Finset ℝ)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    {C D : OrderedFKDyadicIndex (E⊕V)→Bool} (h : C≤D) :
    orderedFKWindowJoint_eventual s d Q S A C → orderedFKWindowJoint_eventual s d Q S A D :=
  fun hC=>hC.mono fun n hn=>orderedFKWindowJoint_dyadic_mono s d Q S A h n hn

theorem orderedFKWindowJoint_eventual_measurable [Fintype V] [Fintype E]
    (s d : E→V) (Q : Finset ℝ) (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) :
    MeasurableSet {C | orderedFKWindowJoint_eventual s d Q S A C} := by
  have h : {C | orderedFKWindowJoint_eventual s d Q S A C} =
      ⋃ j : ℕ,⋂ n : ℕ,⋂ _ : j≤n,{C | orderedFKWindowJoint_dyadic s d Q S A C n} := by
    ext C
    simp [orderedFKWindowJoint_eventual,Filter.eventually_atTop]
  rw [h]
  exact MeasurableSet.iUnion fun j=>MeasurableSet.iInter fun n=>MeasurableSet.iInter
    fun _ : j≤n=>orderedFKWindowJoint_dyadic_measurable s d Q S A n

theorem orderedFKWindowJoint_eventual_stable_of_window_marksets
    (isDeath : Γ→Bool) (Ck : ℕ→(OrderedFKDyadicIndex Γ→Bool)) (C : OrderedFKDyadicIndex Γ→Bool)
    (hCk : ∀ k,OrderedFKDyadicConsistent isDeath (Ck k))
    (hC : OrderedFKDyadicConsistent isDeath C) (f : E⊕V→Γ)
    (eCk : ∀ i a n k,∀ᶠ m in atTop,Ck i∉orderedFKDyadicEndpointEvent isDeath (f a) n k m)
    (eC : ∀ a n k,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath (f a) n k m)
    (hSet : ∀ᶠ k in atTop,∀ a,
      orderedFKDecodedTimes isDeath (Ck k) (f a)=orderedFKDecodedTimes isDeath C (f a))
    (s d : E→V) (Q : Finset ℝ) (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) :
    ∀ᶠ k in atTop,
      orderedFKWindowJoint_eventual s d Q S A (orderedFKDyadicRestrict f (Ck k)) ↔
      orderedFKWindowJoint_eventual s d Q S A (orderedFKDyadicRestrict f C) := by
  filter_upwards [hSet] with k hk
  have he (n : ℕ) := orderedFKDyadicCodeMeshOpen_eq_of_window_marksets isDeath (Ck k) C
    (hCk k) hC f (eCk k) eC hk n
  simp only [orderedFKWindowJoint_eventual,orderedFKWindowJoint_dyadic]
  simp_rw [he]

section Marked
variable [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]

theorem orderedFKWindowJoint_stable_under_supported_marks (s d : E→V)
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ)
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) :
    ∀ᶠ M : ℕ in atTop,
      orderedFKWindowJoint_mesh s d Q S A (graphPoissonSampleOpen w.2 M) ↔
        orderedFKWindowJoint_circle s d Q S A w := by
  let P := circleGraphTimeSet w Q
  let t := circleGraphPhases w Q
  have hsur : Set.range t=P := P.range_orderEmbOfFin rfl
  have hunit (i : Fin P.card) : t i∈Set.Ico (0:ℝ) 1 := by
    have hi : t i∈P := P.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with h|h
    · exact hQ _ h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ hW j
  have hmark (j : Fin w.1) : (w.2 j).2∈Set.range t := by
    rw [hsur]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hMonotone : StrictMono t := (P.orderEmbOfFin rfl).strictMono
  filter_upwards [eventually_circleSampleGridBits_eq_marked w.2 t hMonotone hunit hmark]
    with M hM
  obtain ⟨m,hm,hmax,hcell,_⟩ := hM
  apply orderedFKWindowJoint_eq_at_goodMesh s d w Q M hW hQ ?_ ?_ S A
  · intro i j hij
    change halfOpenCircleCell M (t i) < halfOpenCircleCell M (t j)
    rw [←hcell i,←hcell j]
    apply hm
    change i.val < j.val
    exact hij
  · intro i
    change halfOpenCircleCell M (t i)<Fin.last M
    rw [←hcell i,←hmax]
    exact hm (Fin.castSucc_lt_last i)

variable [Nonempty V]

theorem orderedFKWindowJoint_eventual_physicalFree_ae (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) :
    ∀ᵐ w ∂orderedPhysicalFKFreeMarkLaw s d J hJ g hg,
      orderedFKWindowJoint_eventual s d Q S A (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) ↔
      orderedFKWindowJoint_circle s d Q S A w := by
  refine Filter.Eventually.filter_mono
    (orderedPhysicalFKFreeMarkLaw_absolutelyContinuous s d J hJ g hg).ae_le ?_
  let r := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let p := orderedGraphPhysicalTagMass (V:=V) J hJ g hg
  change ∀ᵐ w ∂markedPoissonCircleLaw r p,_
  filter_upwards [markedPoissonCircle_ae_timeSupport r p
    (orderedGraphPhysicalTagMass_sum (V:=V) J hJ g hg) Q] with w hw
  have hb := (show Tendsto orderedFKDyadicMeshSize atTop atTop from by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    have h : n<2^n := n.lt_two_pow_self
    unfold orderedFKDyadicMeshSize
    omega).eventually (orderedFKWindowJoint_stable_under_supported_marks s d w Q
      (fun j=>(hw j).1) hQ S A)
  have he : ∀ᶠ n in atTop,orderedFKWindowJoint_dyadic s d Q S A
      (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) n ↔ orderedFKWindowJoint_circle s d Q S A w := by
    filter_upwards [hb] with n hn
    unfold orderedFKWindowJoint_dyadic
    rw [orderedFKDyadicCodeMeshOpen_physical w (fun j=>(hw j).1)]
    exact hn
  constructor
  · intro hc
    obtain ⟨n,hn,ht⟩ := (he.and hc).exists
    exact hn.1 ht
  · intro hc
    exact he.mono fun _ hn=>hn.2 hc

end Marked
end TFIMCKG
