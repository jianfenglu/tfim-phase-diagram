module
public import TFIMCKG.OrderedFKFiniteWiredPhysicalMarkLaw

/-! A measurable finite wired trace law realizes the literal
cluster-weighted marked Poisson trace, with no hypothesis of a global
mark law or thermodynamic convergence. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology BigOperators NNReal

variable {V E : Type} [Fintype V] [Fintype E] [Nonempty V]
variable [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]

def orderedWiredStableBit {Ω : Type*} (f : ℕ→Ω→Bool) (w : Ω) : Bool :=
  if ∀ᶠ M in atTop,f M w=true then true else false

theorem orderedWiredStableBit_measurable {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ→Ω→Bool) (hf : ∀ M,Measurable (f M)) :
    Measurable (orderedWiredStableBit f) := by
  have he : {w | ∀ᶠ M in atTop,f M w=true} =
      ⋃ n : ℕ,⋂ M : ℕ,⋂ _ : M≥n,(f M) ⁻¹' {true} := by
    ext w; simp [Filter.eventually_atTop]
  exact Measurable.ite (by rw [he]; exact MeasurableSet.iUnion (fun n=>MeasurableSet.iInter
    (fun M=>MeasurableSet.iInter (fun _ : M≥n=>hf M (measurableSet_singleton true)))))
    measurable_const measurable_const

theorem orderedWiredStableBit_eq {Ω : Type*} (f : ℕ→Ω→Bool) (w : Ω) (b : Bool)
    (h : ∀ᶠ M in atTop,f M w=b) : orderedWiredStableBit f w=b := by
  cases b
  · have hn : ¬∀ᶠ M in atTop,f M w=true := by
      intro h'
      obtain ⟨_,ha,hb⟩ := (h.and h').exists
      exact Bool.false_ne_true (ha.symm.trans hb)
    simp [orderedWiredStableBit,hn]
  · simp [orderedWiredStableBit,h]

def orderedWiredMeasurableCircleTrace (s d : E→V) (P : Set V) (Q : Finset ℝ)
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) : OrderedFKColorTrace (CircleGraphQuery V Q) :=
  (fun i j=>orderedWiredStableBit (fun M z=>
    (orderedMeshPinnedTrace M s d P Q (graphPoissonSampleOpen z.2 M)).1 i j) w,
    fun i=>orderedWiredStableBit (fun M z=>
    (orderedMeshPinnedTrace M s d P Q (graphPoissonSampleOpen z.2 M)).2 i) w)

omit [Nonempty V] in
theorem orderedWiredMeasurableCircleTrace_measurable (s d : E→V) (P : Set V) (Q : Finset ℝ) :
    Measurable (orderedWiredMeasurableCircleTrace s d P Q) := by
  unfold orderedWiredMeasurableCircleTrace
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact orderedWiredStableBit_measurable _ (fun M=>orderedFK_markedMeshObservable_measurable M
      (fun a=>(orderedMeshPinnedTrace M s d P Q a).1 i j))
  · apply Measurable.of_eval
    intro i
    exact orderedWiredStableBit_measurable _ (fun M=>orderedFK_markedMeshObservable_measurable M
      (fun a=>(orderedMeshPinnedTrace M s d P Q a).2 i))

theorem orderedWiredMeasurableCircleTrace_ae (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1) :
    orderedWiredMeasurableCircleTrace s d P Q =ᵐ[orderedPhysicalFKWiredMarkLaw s d P J hJ g hg]
      orderedCirclePinnedTrace s d P Q := by
  apply (orderedPhysicalFKWiredMarkLaw_absolutelyContinuous s d P J hJ g hg).ae_le
  let r := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let p := orderedGraphPhysicalTagMass (V:=V) J hJ g hg
  change ∀ᵐ w ∂markedPoissonCircleLaw r p,_
  filter_upwards [orderedPoisson_pinnedTrace_eventually s d P r p
    (orderedGraphPhysicalTagMass_sum J hJ g hg) Q hQ] with w hw
  apply Prod.ext
  · funext i j
    exact orderedWiredStableBit_eq _ _ _ (hw.mono (fun _ hm=>congrArg (fun T=>(T.1 i j)) hm))
  · funext i
    exact orderedWiredStableBit_eq _ _ _ (hw.mono (fun _ hm=>congrArg (fun T=>(T.2 i)) hm))

variable {I : Type}

def orderedPhysicalWiredTraceLaw (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (obs : I→CircleGraphQuery V Q) : Measure (OrderedFKColorTrace I) :=
  (orderedPhysicalFKWiredMarkLaw s d P J hJ g hg).map
    (fun w=>let C := orderedWiredMeasurableCircleTrace s d P Q w
      (fun i j=>C.1 (obs i) (obs j),fun i=>C.2 (obs i)))

theorem orderedPhysicalWiredTraceLaw_integral (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1) (obs : I→CircleGraphQuery V Q)
    (F : OrderedFKColorTrace I→ℝ) (hF : Measurable F) :
    (∫ T,F T ∂orderedPhysicalWiredTraceLaw s d P J hJ g hg Q obs)=
      ∫ w,(let C := orderedCirclePinnedTrace s d P Q w
        F (fun i j=>C.1 (obs i) (obs j),fun i=>C.2 (obs i)))
        ∂orderedPhysicalFKWiredMarkLaw s d P J hJ g hg := by
  let U (w : PoissonIIDMarks ((E⊕V)×ℝ)) : OrderedFKColorTrace I :=
    let C := orderedWiredMeasurableCircleTrace s d P Q w
    (fun i j=>C.1 (obs i) (obs j),fun i=>C.2 (obs i))
  have hC := orderedWiredMeasurableCircleTrace_measurable s d P Q
  have hU : Measurable U :=
    (Measurable.of_eval (fun i=>Measurable.of_eval (fun j=>
      (measurable_pi_apply (obs j)).comp ((measurable_pi_apply (obs i)).comp (measurable_fst.comp hC))))).prodMk
      (Measurable.of_eval (fun i=>(measurable_pi_apply (obs i)).comp (measurable_snd.comp hC)))
  change (∫ T,F T ∂(orderedPhysicalFKWiredMarkLaw s d P J hJ g hg).map U)=_
  rw [integral_map hU.aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [orderedWiredMeasurableCircleTrace_ae s d P J hJ g hg Q hQ] with w hw
  simp only [U,hw]

end TFIMCKG
