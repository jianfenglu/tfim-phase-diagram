module
public import TFIMCKG.OrderedFKAmbientHaloTraceWindow
public import TFIMCKG.OrderedFKWiredPairEnvelopeAE
public import TFIMCKG.OrderedFKAmbientPartitionSqueeze

/-! Full finite word of moving shell flags and wired pairs. The a.e.
uniqueness hypothesis is stated in terms of the measurable decreasing
wall-intersection flags, without assuming it from the BG cylinder
limit alone. The final mask is any fixed Boolean readout. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology BigOperators
set_option warn.classDefReducibility false
attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

variable {I : Type} [Fintype I]

def orderedFKAmbientHaloLimitTraceFamily (b : ℕ) (p : I→OrderedContinuumFKPoint)
    (x : ∀ n : ℕ,I→Site (2*(b+n)+1)) : OrderedFKHaloTraceIndex I→Set OrderedFKAmbientDyadicCode
  | .inl (i,j)=>orderedContinuumFKReached orderedFKAmbientInsideConnection (p i) (p j)
  | .inr i=>⋂ n,orderedFKAmbientHaloFixedHit (b+n) (x n i) (p i).2.val

theorem ordered_BG_fixedIntrinsicPair_wired_tendsto
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg ν)
    (R : ℕ) (p q : OrderedContinuumFKPoint) (x y : Site (2*R+1))
    (hx : orderedCenteredPhysicalSite R x=p.1) (hy : orderedCenteredPhysicalSite R y=q.1) :
    Tendsto (fun m=>(orderedFKAmbientWiredShellDyadicLaw m K hK g hg).real
      (orderedFKAmbientInsideConnection R p q)) atTop
      (𝓝 ((ν : Measure OrderedFKAmbientDyadicCode).real (orderedFKAmbientInsideConnection R p q))) := by
  let S : Finset Unit := Finset.univ
  let Q := orderedFKWindowPairClockSet S (fun _=>p) (fun _=>q)
  let A := orderedFKAmbientWindowPairAtom R S (fun _=>p) (fun _=>q) (fun _=>x) (fun _=>y)
  have hQ := orderedFKWindowPairClockSet_support S (fun _=>p) (fun _=>q)
  have hf (z : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)) :
      orderedFKAmbientIsDeath (orderedFKCenteredTag R z)=orderedFKTagIsDeath z := by
    cases z <;> rfl
  have h := orderedFKWindowJoint_wiredAmbient_tendsto K g hK hg orderedRectBondSrc orderedRectBondDst
    Q hQ (Finset.univ : Finset S) A (orderedFKCenteredTag R) hf ν hBG
  have hE := orderedFKAmbientInsideJoint_eq_windowEvent R S (fun _=>p) (fun _=>q)
    (fun _=>x) (fun _=>y) (fun _=>hx) (fun _=>hy)
  have hJ : orderedFKAmbientInsideJoint R S (fun _=>p) (fun _=>q)=orderedFKAmbientInsideConnection R p q := by
    ext C
    simp [orderedFKAmbientInsideJoint,S]
  rw [hJ] at hE
  simpa only [orderedFKWindowCodeEvent,←hE,Q,A] using h

theorem ordered_BG_movingHaloTraceWord_tendsto
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg ν)
    (b : ℕ) (p : I→OrderedContinuumFKPoint) (x : ∀ n : ℕ,I→Site (2*(b+n)+1))
    (hx : ∀ n i,orderedCenteredPhysicalSite (b+n) (x n i)=(p i).1)
    (hUnique : ∀ i j, ∀ᵐ C ∂(ν : Measure OrderedFKAmbientDyadicCode),
      C∈orderedFKAmbientHaloLimitTraceFamily b p x (.inr i) →
      C∈orderedFKAmbientHaloLimitTraceFamily b p x (.inr j) →
      C∈orderedFKAmbientHaloLimitTraceFamily b p x (.inl (i,j)))
    (B : Set (OrderedFKHaloTraceIndex I→Bool)) :
    Tendsto (fun n=>(orderedFKAmbientWiredShellDyadicLaw (b+n) K hK g hg).real
      (orderedFKEventWordSet (orderedFKAmbientHaloTraceFamily (b+n) p (x n)) B)) atTop
      (𝓝 ((ν : Measure OrderedFKAmbientDyadicCode).real
        (orderedFKEventWordSet (orderedFKAmbientHaloLimitTraceFamily b p x) B))) := by
  let μ := (ν : Measure OrderedFKAmbientDyadicCode)
  let μs n := orderedFKAmbientWiredShellDyadicLaw (b+n) K hK g hg
  let _ (n : ℕ) : IsProbabilityMeasure (μs n) := orderedFKAmbientWiredShellDyadicLaw_isProbability _ _ _ _ _
  let L n := orderedFKAmbientHaloTraceFamily (b+n) p (x n)
  let T := orderedFKAmbientHaloLimitTraceFamily b p x
  let A n i := orderedFKAmbientHaloFixedHit (b+n) (x n i) (p i).2.val
  let C n i j := orderedFKAmbientInsideConnection (b+n+1) (p i) (p j)
  have hb : Tendsto (fun n : ℕ=>b+n) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  have hA (i : I) : Antitone (fun n=>A n i) :=
    fun n m h=>orderedFKAmbientHaloFixedHit_subset_of_physical (Nat.add_le_add_left h b)
      (x n i) (x m i) (p i).2.val ((hx n i).trans (hx m i).symm)
  have hC (i j : I) : Monotone (fun n=>C n i j) :=
    fun n m h=>orderedFKAmbientInsideConnection_mono_window _ _ (by omega)
  have hUnion (i j : I) : (⋃ n,C n i j)=T (.inl (i,j)) := by
    ext c
    apply Iff.intro
    · intro h
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨b+n+1,hn⟩
    · intro h
      obtain ⟨R,hr⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨R,orderedFKAmbientInsideConnection_mono_window _ _ (by omega) hr⟩
  have hLM (n : ℕ) : ∀ k,MeasurableSet (L n k) := orderedFKAmbientHaloTraceFamily_measurable _ _ _
  have hTM (k : OrderedFKHaloTraceIndex I) : MeasurableSet (T k) := by
    rcases k with ⟨i,j⟩|i
    · rw [←hUnion]
      exact MeasurableSet.iUnion (fun _=>orderedFKAmbientInsideConnection_measurable _ _ _)
    · exact MeasurableSet.iInter (fun _=>orderedFKAmbientHaloFixedHit_measurable _ _ _)
  have hEx {z : OrderedFKAmbientDyadicCode} (hs : OrderedFKAmbientSimpleDecoded z) (n m : ℕ)
      (hnm : n≤m) (i j : I) : z∈C m i j → z∈L n (.inl (i,j)) :=
    orderedFKAmbientHaloUpperPair_of_largerIntrinsic (Nat.add_le_add_left hnm b)
      (p i) (p j) (x n i) (x n j) (hx n i) (hx n j) z hs
  have hIncl {z : OrderedFKAmbientDyadicCode} (hs : OrderedFKAmbientSimpleDecoded z) (n m : ℕ)
      (hnm : n≤m) (k : OrderedFKHaloTraceIndex I) : z∈L m k→z∈L n k := by
    rcases k with ⟨i,j⟩|i
    · rintro (h|⟨hi,hj⟩)
      · exact hEx hs n m hnm i j h
      · exact Or.inr ⟨hA i hnm hi,hA j hnm hj⟩
    · intro h
      exact hA i hnm h
  have hFix (w : ℕ) (D : Set (OrderedFKHaloTraceIndex I→Bool)) :
      Tendsto (fun n=>(μs n).real (orderedFKEventWordSet (L w) D)) atTop
        (𝓝 (μ.real (orderedFKEventWordSet (L w) D))) :=
    (ordered_BG_fixedHaloTraceWord_tendsto K g hK hg ν hBG (b+w) p (x w) (hx w) D).comp hb
  have hMass (w : ℕ) (k : OrderedFKHaloTraceIndex I) :
      Tendsto (fun n=>(μs n).real (L w k)) atTop (𝓝 (μ.real (L w k))) := by
    have H := hFix w {a | a k=true}
    have hE : orderedFKEventWordSet (L w) {a | a k=true}=L w k := by
      ext z; simp [orderedFKEventWordSet,orderedFKEventWord]
    simpa only [hE] using H
  have hGood := ordered_BG_wiredAmbientSimpleDecoded K g hK hg ν hBG
  have hLowerUpper (i j : I) :
      Tendsto (fun n=>μ.real (C n i j)) atTop (𝓝 (μ.real (T (.inl (i,j))))) ∧
      Tendsto (fun n=>μ.real (L n (.inl (i,j)))) atTop (𝓝 (μ.real (T (.inl (i,j))))) := by
    rw [←hUnion]
    exact orderedFKWiredPairUpper_measure_limits_ae μ (fun n=>C n i j) (fun n=>A n i) (fun n=>A n j)
      (fun _=>⟨orderedFKAmbientInsideConnection_measurable _ _ _,orderedFKAmbientHaloFixedHit_measurable _ _ _,
        orderedFKAmbientHaloFixedHit_measurable _ _ _⟩) (hC i j) (hA i) (hA j)
      (hGood.mono (fun _ hs n m h=>hEx hs n m h i j))
      ((hUnique i j).mono (fun z h hz=>by rw [hUnion]; exact h hz.1 hz.2))
  have hTail (k : OrderedFKHaloTraceIndex I) :
      Tendsto (fun n=>μ.real (L n k)) atTop (𝓝 (μ.real (T k))) := by
    rcases k with ⟨i,j⟩|i
    · exact (hLowerUpper i j).2
    · exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iInter_atTop (fun _=>(orderedFKAmbientHaloFixedHit_measurable _ _ _).nullMeasurableSet)
          (hA i) ⟨0,measure_ne_top μ _⟩)
  have hOne (k : OrderedFKHaloTraceIndex I) :
      Tendsto (fun n=>(μs n).real (L n k)) atTop (𝓝 (μ.real (T k))) := by
    rcases k with ⟨i,j⟩|i
    · apply orderedFK_window_Tendsto_from_same_test_bounds
        (b:=fun n=>μ.real (C n i j)) (d:=fun n=>μ.real (L n (.inl (i,j))))
        (c:=fun w n=>(μs n).real (C w i j)) (e:=fun w n=>(μs n).real (L w (.inl (i,j))))
        (hLowerUpper i j).1 (hLowerUpper i j).2 _ (fun w=>hMass w _) _ _
      · intro w
        let r := b+w
        let X := orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl (x w i))
        let Y := orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl (x w j))
        exact (ordered_BG_fixedIntrinsicPair_wired_tendsto K g hK hg ν hBG _ _ _ X Y
          ((orderedCenteredDLR_innerPhysical _ _).trans (hx w i))
          ((orderedCenteredDLR_innerPhysical _ _).trans (hx w j))).comp hb
      · intro w
        filter_upwards [eventually_ge_atTop w] with n hn
        exact measureReal_mono (fun z hz=>Or.inl (hC i j hn hz))
      · intro w
        filter_upwards [eventually_ge_atTop w] with n hn
        have H := orderedFKAmbientWiredShellFiniteSimpleDecoded_ae (b+n) K g hK hg
        exact ENNReal.toReal_mono (measure_ne_top (μs n) _)
          (measure_mono_ae (H.mono (fun _ hs=>hIncl hs w n hn _)))
    · exact ordered_BG_movingHaloHit_prob_tendsto_inter K g hK hg ν hBG b (p i) (fun n=>x n i) (fun n=>hx n i)
  apply orderedFKEventWord_moving_tendsto μs μ L L T B hLM hTM _ _ hOne hMass hTail (fun w=>hFix w B)
  · intro n
    filter_upwards [hGood] with z hs k
    rcases k with ⟨i,j⟩|i
    · rw [←hUnion]
      intro h
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
      rcases le_total m n with h|h
      · exact Or.inl (hC i j h hm)
      · exact hEx hs n m h i j hm
    · exact fun h=>Set.mem_iInter.mp h n
  · intro w
    filter_upwards [eventually_ge_atTop w] with n hn
    exact (orderedFKAmbientWiredShellFiniteSimpleDecoded_ae (b+n) K g hK hg).mono
      (fun _ hs=>hIncl hs w n hn)

end TFIMCKG
