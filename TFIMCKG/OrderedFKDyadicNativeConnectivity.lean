module
public import TFIMCKG.OrderedFKDyadicMeshStability
public import TFIMCKG.OrderedFKDyadicFiniteMarkReadback

/-! The dyadic readout on a finite physical graph gives exactly its
genuine half-open binned edge mask. The eventual graph connectivity
test is increasing in the dyadic code, not in each successive mesh.
Physical validity follows from the native Poisson connectivity
stabilization (no coincident marks or observed mark times a.e.). -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical BigOperators NNReal Topology

def orderedFKDyadicMeshSize (n : ℕ) : ℕ := 2^n-1

theorem orderedFKDyadicMeshSize_succ (n : ℕ) : orderedFKDyadicMeshSize n+1=2^n := by
  have h : 0<(2:ℕ)^n := by positivity
  unfold orderedFKDyadicMeshSize
  omega

private theorem orderedFKDyadicMeshSize_tendsto :
    Tendsto orderedFKDyadicMeshSize atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b+1)] with n hn
  have h : n<2^n := n.lt_two_pow_self
  unfold orderedFKDyadicMeshSize
  omega

theorem orderedFKDyadicHalfOpenCell_iff (n : ℕ) {t : ℝ} (ht : t∈Set.Ico 0 1)
    (j : Fin (orderedFKDyadicMeshSize n+1)) :
    halfOpenCircleCell (orderedFKDyadicMeshSize n) t=j ↔
      t∈orderedFKDyadicCell n j.val := by
  have h : (((orderedFKDyadicMeshSize n+1:ℕ):ℝ))=(2:ℝ)^n := by
    rw [orderedFKDyadicMeshSize_succ,Nat.cast_pow,Nat.cast_ofNat]
  have hpos : 0<(2:ℝ)^n := by positivity
  rw [Fin.ext_iff]
  have he : ((halfOpenCircleCell (orderedFKDyadicMeshSize n) t).val:ℤ)=
      fkTimeBin (orderedFKDyadicMeshSize n+1) t :=
    orderedHalfOpenCircleCell_intVal ht
  rw [show (halfOpenCircleCell (orderedFKDyadicMeshSize n) t).val=j.val ↔
      ((halfOpenCircleCell (orderedFKDyadicMeshSize n) t).val:ℤ)=(j.val:ℤ) by exact_mod_cast Iff.rfl,
    he,fkTimeBin,h]
  rw [show (⌊(2:ℝ)^n*t⌋:ℤ)=(j.val:ℤ) ↔ (j.val:ℤ)≤⌊(2:ℝ)^n*t⌋ ∧
      ⌊(2:ℝ)^n*t⌋<(j.val:ℤ)+1 by omega, Int.le_floor,Int.floor_lt]
  unfold orderedFKDyadicCell
  rw [Set.mem_Ico,div_le_iff₀ hpos,lt_div_iff₀ hpos]
  push_cast
  rw [mul_comm t]

section Graph
variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]

def orderedFKDyadicCodeMeshOpen (C : OrderedFKDyadicIndex (E⊕V)→Bool) (n : ℕ) :
    GraphFKEdge V E (orderedFKDyadicMeshSize n)→Bool
  | .inl (e,j)=>C (.inl e,n,j.val)
  | .inr (x,j)=>C (.inr x,n,j.val)

omit [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)] in
theorem orderedFKDyadicCodeMeshOpen_monotone (n : ℕ) :
    Monotone (fun C : OrderedFKDyadicIndex (E⊕V)→Bool=>orderedFKDyadicCodeMeshOpen C n) := by
  intro C D h e
  rcases e with ⟨a,j⟩|⟨a,j⟩ <;> apply h

theorem orderedFKDyadicCodeMeshOpen_physical (w : PoissonIIDMarks ((E⊕V)×ℝ))
    (hw : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico 0 1) (n : ℕ) :
    orderedFKDyadicCodeMeshOpen (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) n=
      graphPoissonSampleOpen w.2 (orderedFKDyadicMeshSize n) := by
  let M := orderedFKDyadicMeshSize n
  have eqv (a : E⊕V) (j : Fin (M+1)) : orderedFKMarkOccupies id w (a,n,j.val) ↔
      orderedFKMeshHasMark (graphPoissonSampleOpen w.2 M) a j := by
    rw [orderedFKMeshHasMark_poisson_iff]
    constructor
    · rintro ⟨l,hl,hT⟩
      exact ⟨l,hl,(orderedFKDyadicHalfOpenCell_iff n (hw l) j).2 hT⟩
    · rintro ⟨l,hl,hT⟩
      exact ⟨l,hl,(orderedFKDyadicHalfOpenCell_iff n (hw l) j).1 hT⟩
  funext e
  rcases e with ⟨a,j⟩|⟨a,j⟩
  · have hh := eqv (.inl a) j
    change orderedFKMarkOccupies id w (.inl a,n,j.val) ↔ _ = true at hh
    change decide (orderedFKMarkOccupies id w (.inl a,n,j.val))=_
    by_cases h : orderedFKMarkOccupies id w (.inl a,n,j.val)
    · simpa [h] using (hh.mp h).symm
    · have hn := mt hh.mpr h
      cases hb : graphPoissonSampleOpen w.2 M (.inl (a,j)) <;> simp_all
  · have hh := eqv (.inr a) j
    change orderedFKMarkOccupies id w (.inr a,n,j.val) ↔ _ = false at hh
    change (!(decide (orderedFKMarkOccupies id w (.inr a,n,j.val))))=_
    by_cases h : orderedFKMarkOccupies id w (.inr a,n,j.val)
    · simpa [h] using (hh.mp h).symm
    · have hn := mt hh.mpr h
      cases hb : graphPoissonSampleOpen w.2 M (.inr (a,j)) <;> simp_all

def orderedFKDyadicCodeEventuallyConnected (src dst : E→V)
    (C : OrderedFKDyadicIndex (E⊕V)→Bool) (x y : V) (t u : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let M := orderedFKDyadicMeshSize n
    fkIntrinsicConnected (graphFKSrc src) (graphFKDst dst) (orderedFKDyadicCodeMeshOpen C n)
      (x,halfOpenCircleCell M t) (y,halfOpenCircleCell M u)

omit [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)] in
theorem orderedFKDyadicCodeEventuallyConnected_mono (src dst : E→V)
    {C D : OrderedFKDyadicIndex (E⊕V)→Bool} (h : C≤D) (x y : V) (t u : ℝ) :
    orderedFKDyadicCodeEventuallyConnected src dst C x y t u →
      orderedFKDyadicCodeEventuallyConnected src dst D x y t u := by
  intro hc
  exact hc.mono fun n hn=>fkIntrinsicConnected_mono (orderedFKDyadicCodeMeshOpen_monotone n h) hn

theorem orderedFKDyadicCodeEventuallyConnected_physical_ae (src dst : E→V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ i,p i=1)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1) :
    ∀ᵐ w ∂markedPoissonCircleLaw r p,
      ∃ L : ℕ,∃ t : Fin L→ℝ,StrictMono t ∧
        (∀ q∈Q,q∈Set.range t) ∧
        ∀ (x y : V) (i j : Fin L),
          orderedFKDyadicCodeEventuallyConnected src dst
            (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) x y (t i) (t j) ↔
          fkIntrinsicConnected (markedSrc src)
            (markedDst dst (fun i : Fin (L+1)=>i+1))
            (graphPoissonMarkedOpen w.2 (Fin.snoc (α := fun _=>ℝ) t 1))
            (x,i.castSucc) (y,j.castSucc) := by
  filter_upwards [markedPoissonCircle_ae_timeSupport r p hp Q,
    graphPoissonSample_connectivity_eventually_stable src dst r p hp Q hQ] with w hw hs
  obtain ⟨L,t,hm,hq,h⟩ := hs
  refine ⟨L,t,hm,hq,fun x y i j=>?_⟩
  have he := orderedFKDyadicMeshSize_tendsto.eventually h
  constructor
  · intro hc
    obtain ⟨n,hn,hc⟩ := (he.and hc).exists
    rw [orderedFKDyadicCodeMeshOpen_physical w (fun l=>(hw l).1)] at hc
    exact (hn x y i j).1 hc
  · intro hc
    filter_upwards [he] with n hn
    rw [orderedFKDyadicCodeMeshOpen_physical w (fun l=>(hw l).1)]
    exact (hn x y i j).2 hc

omit [MeasurableSpace (E⊕V)] in
/-- As a set of codes, an intrinsic graph tail query is a measurable
increasing event. The tails do not assume pointwise monotonicity in n. -/
theorem orderedFKDyadicCodeEventuallyConnected_measurable (src dst : E→V)
    (x y : V) (t u : ℝ) :
    MeasurableSet {C : OrderedFKDyadicIndex (E⊕V)→Bool |
      orderedFKDyadicCodeEventuallyConnected src dst C x y t u} := by
  let F (n : ℕ) (C : OrderedFKDyadicIndex (E⊕V)→Bool) : Bool :=
    let M := orderedFKDyadicMeshSize n
    decide (fkIntrinsicConnected (graphFKSrc src) (graphFKDst dst) (orderedFKDyadicCodeMeshOpen C n)
      (x,halfOpenCircleCell M t) (y,halfOpenCircleCell M u))
  have hF (n : ℕ) : Measurable (F n) := by
    let M := orderedFKDyadicMeshSize n
    have hA : Measurable (fun C : OrderedFKDyadicIndex (E⊕V)→Bool=>orderedFKDyadicCodeMeshOpen C n) := by
      apply Measurable.of_eval
      rintro (⟨a,j⟩|⟨a,j⟩)
      · exact measurable_pi_apply ((Sum.inl a : E⊕V),n,j.val)
      · exact measurable_pi_apply ((Sum.inr a : E⊕V),n,j.val)
    exact (measurable_of_finite (fun A : GraphFKEdge V E M→Bool=>
      decide (fkIntrinsicConnected (graphFKSrc src) (graphFKDst dst) A
        (x,halfOpenCircleCell M t) (y,halfOpenCircleCell M u)))).comp hA
  have hEq : {C : OrderedFKDyadicIndex (E⊕V)→Bool |
      orderedFKDyadicCodeEventuallyConnected src dst C x y t u} =
      ⋃ n : ℕ,⋂ m : ℕ,⋂ _ : m≥n,F m ⁻¹' ({true} : Set Bool) := by
    ext C
    simp [orderedFKDyadicCodeEventuallyConnected,Filter.eventually_atTop,F]
  rw [hEq]
  exact MeasurableSet.iUnion (fun n=>MeasurableSet.iInter (fun m=>
    MeasurableSet.iInter (fun _ : m≥n=>hF m (measurableSet_singleton true))))

variable [MeasurableSingletonClass (E⊕V)] [Nonempty V]

/-- This is the literal canonical finite FK connectivity event and the
actual normalized physical law, not an abstract grid separator. -/
theorem orderedFKDyadicCodeEventuallyConnected_physicalFree_ae (src dst : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (x y : CircleGraphQuery V Q) :
    ∀ᵐ w ∂orderedPhysicalFKFreeMarkLaw src dst J hJ g hg,
      orderedFKDyadicCodeEventuallyConnected src dst
        (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) x.1 y.1 x.2.val y.2.val ↔
      circleGraphMarkedConnected src dst Q x.1 y.1 x.2.val y.2.val x.2.property y.2.property w := by
  refine Filter.Eventually.filter_mono
    (orderedPhysicalFKFreeMarkLaw_absolutelyContinuous src dst J hJ g hg).ae_le ?_
  let r := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let p := orderedGraphPhysicalTagMass (V:=V) J hJ g hg
  change ∀ᵐ w ∂markedPoissonCircleLaw r p, _
  have hp := orderedGraphPhysicalTagMass_sum (V:=V) J hJ g hg
  filter_upwards [markedPoissonCircle_ae_timeSupport r p hp Q,
    graphPoissonSample_observations_eventually src dst r p hp Q hQ] with w hw hs
  have he := orderedFKDyadicMeshSize_tendsto.eventually hs
  constructor
  · intro hc
    obtain ⟨n,hn,hc⟩ := (he.and hc).exists
    rw [orderedFKDyadicCodeMeshOpen_physical w (fun l=>(hw l).1)] at hc
    have ht : meshCircleQueries (orderedFKDyadicMeshSize n) src dst Q
        (graphPoissonSampleOpen w.2 (orderedFKDyadicMeshSize n)) x y=true :=
      decide_eq_true hc
    rw [hn.2] at ht
    exact of_decide_eq_true ht
  · intro hc
    filter_upwards [he] with n hn
    rw [orderedFKDyadicCodeMeshOpen_physical w (fun l=>(hw l).1)]
    have ht : meshCircleQueries (orderedFKDyadicMeshSize n) src dst Q
        (graphPoissonSampleOpen w.2 (orderedFKDyadicMeshSize n)) x y=true := by
      rw [hn.2]
      exact decide_eq_true hc
    exact of_decide_eq_true ht

/-- Decode the native finite physical FK law, not merely its reference
Poisson process. Its density preserves the half-open chart a.e. -/
theorem orderedFKDecodedTimes_physicalFreeReadback_ae (src dst : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) :
    ∀ᵐ w ∂orderedPhysicalFKFreeMarkLaw src dst J hJ g hg,
      (∀ a,orderedFKDecodedTimes orderedFKTagIsDeath
        (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) a=orderedFKFiniteMarkTimes id w a) ∧
      OrderedFKDyadicZeroPad orderedFKTagIsDeath (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) := by
  refine Filter.Eventually.filter_mono
    (orderedPhysicalFKFreeMarkLaw_absolutelyContinuous src dst J hJ g hg).ae_le ?_
  let r := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let p := orderedGraphPhysicalTagMass (V:=V) J hJ g hg
  change ∀ᵐ w ∂markedPoissonCircleLaw r p, _
  filter_upwards [markedPoissonCircle_ae_timeSupport r p
    (orderedGraphPhysicalTagMass_sum (V:=V) J hJ g hg) ∅] with w hw
  exact ⟨fun a=>orderedFKDecodedTimes_finiteMarkReadback id orderedFKTagIsDeath w a (fun j=>(hw j).1),
    orderedFKDyadicOpenCode_zeroPad id orderedFKTagIsDeath w (fun j=>(hw j).1)⟩

end Graph
end TFIMCKG
