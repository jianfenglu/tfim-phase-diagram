module
public import TFIMCKG.OrderedFKStableObservableLimit
public import TFIMCKG.OrderedPoissonStripLimit

/-! Common-sample stability of the *whole* two-arm local-uniqueness
failure. Both intrinsic test arms use their own whole-clock path,
while their nonconnection is tested in the larger ambient box. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators NNReal Topology

variable {V E : Type*}

def orderedGraphTwoArmFailure {P : Type*}
    (A B : V → Prop) (inner ambient : V×P → V×P → Prop) : Prop :=
  ∃ x y u v, A x.1 ∧ B y.1 ∧ A u.1 ∧ B v.1 ∧
    inner x y ∧ inner u v ∧ ¬ ambient x u

def orderedMeshTwoArmFailure {M : ℕ} (s d : E → V) (H : E → Bool) (A B : V → Prop)
    (a : GraphFKEdge V E M → Bool) : Prop :=
  orderedGraphTwoArmFailure A B
    (fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) (maskedGraphMesh H a))
    (fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) a)

def orderedPhaseTwoArmFailure {L : ℕ} (s d : E → V) (H : E → Bool) (A B : V → Prop)
    (b : E × Fin (L+1) → Bool) (dth : V × Fin (L+1) → Bool) : Prop :=
  orderedGraphTwoArmFailure A B
    (fkIntrinsicConnected (markedSrc s) (markedDst d (fun i : Fin (L+1) => i+1))
      (markedOpen (maskedMarkedBridge H b) dth))
    (fkIntrinsicConnected (markedSrc s) (markedDst d (fun i : Fin (L+1) => i+1)) (markedOpen b dth))

private theorem orderedAnnulusMask_bits {L M : ℕ} (m : Fin (L+1) → Fin (M+1))
    (H : E → Bool) (b : E × Fin (L+1) → Bool) :
    meshMarkedBits m (maskedMarkedBridge H b) = maskedMarkedBridge H (meshMarkedBits m b) := by
  funext e
  apply Bool.eq_iff_iff.mpr
  cases h : H e.1 <;> simp [meshMarkedBits,maskedMarkedBridge,h]

theorem orderedMeshTwoArm_iff_phase {L M : ℕ} (m : Fin (L+1) → Fin (M+1))
    (hm : StrictMono m) (hmax : m (Fin.last L) = Fin.last M)
    (s d : E → V) (H : E → Bool) (A B : V → Prop)
    (b : E × Fin (L+1) → Bool) (dth : V × Fin (L+1) → Bool) :
    orderedMeshTwoArmFailure s d H A B
      (markedOpen (meshMarkedBits m b) (meshMarkedBits m dth)) ↔
      orderedPhaseTwoArmFailure s d H A B b dth := by
  let Q := meshMarkedEquiv m hm hmax
  have hs : graphFKSrc (M:=M) s = markedSrc (P:=Fin (M+1)) s := by
    funext e; rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  have hd : graphFKDst (M:=M) d = markedDst d (fun i : Fin (M+1) => i+1) := by
    funext e; rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  have hMask : maskedGraphMesh H (markedOpen (meshMarkedBits m b) (meshMarkedBits m dth)) =
      markedOpen (meshMarkedBits m (maskedMarkedBridge H b)) (meshMarkedBits m dth) := by
    rw [orderedAnnulusMask_bits]
    funext e; rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  unfold orderedMeshTwoArmFailure orderedPhaseTwoArmFailure orderedGraphTwoArmFailure
  rw [hs,hd,hMask]
  let down : V × Fin (M+1) → V × Fin (L+1) := fun x => (x.1,(Q.symm x.2).1)
  let up : V × Fin (L+1) → V × Fin (M+1) := fun x => (x.1,Q ⟨x.2,0⟩)
  have hu (x) : down (up x) = x := by
    rcases x with ⟨x,t⟩
    change (x,(Q.symm (Q ⟨t,0⟩)).1) = _
    simp
  have hTrue (b' : E × Fin (L+1) → Bool) (x y : V × Fin (M+1)) :
      fkIntrinsicConnected (markedSrc s) (markedDst d (fun t : Fin (M+1) => t+1))
        (markedOpen (meshMarkedBits m b') (meshMarkedBits m dth)) x y ↔
      fkIntrinsicConnected (markedSrc s) (markedDst d (fun t : Fin (L+1) => t+1))
        (markedOpen b' dth) (down x) (down y) :=
    fkUniformMesh_markedConnected_iff m hm hmax s d b' dth x.1 y.1 x.2 y.2
  constructor
  · rintro ⟨x,y,u,v,hx,hy,hu',hv,hXY,hUV,hNo⟩
    exact ⟨down x,down y,down u,down v,hx,hy,hu',hv,
      (hTrue _ x y).mp hXY,(hTrue _ u v).mp hUV,fun h => hNo ((hTrue _ x u).mpr h)⟩
  · rintro ⟨x,y,u,v,hx,hy,hu',hv,hXY,hUV,hNo⟩
    refine ⟨up x,up y,up u,up v,hx,hy,hu',hv,(hTrue _ _ _).mpr ?_,(hTrue _ _ _).mpr ?_,?_⟩
    · simpa only [hu] using hXY
    · simpa only [hu] using hUV
    · intro hh
      exact hNo (by simpa only [hu] using (hTrue _ _ _).mp hh)

variable [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)]

def orderedCircleTwoArmFailure (s d : E → V) (H : E → Bool) (A B : V → Prop)
    (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) : Prop :=
  let t := Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w ∅) 1
  orderedPhaseTwoArmFailure s d H A B
    (fun e : E × Fin ((circleGraphTimeSet w ∅).card+1) => circleSampleMarkedBits w.2 t (.inl e.1,e.2))
    (fun e : V × Fin ((circleGraphTimeSet w ∅).card+1) => circleSampleMarkedBits w.2 t (.inr e.1,e.2))

theorem orderedAnnulusCommonSample_twoArm (s d : E → V) (H : E → Bool) (A B : V → Prop)
    (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1) :
    ∀ᵐ w ∂markedPoissonCircleLaw r p, ∀ᶠ M : ℕ in atTop,
      orderedMeshTwoArmFailure s d H A B (graphPoissonSampleOpen w.2 M) ↔
        orderedCircleTwoArmFailure s d H A B w := by
  filter_upwards [markedPoissonCircle_ae_timeSupport r p hp ∅] with w hw
  let S := circleGraphTimeSet w ∅
  let t := circleGraphPhases w ∅
  have hr : Set.range t = S := S.range_orderEmbOfFin rfl
  have ht (i : Fin S.card) : t i ∈ Set.Ico (0:ℝ) 1 := by
    have hi : t i ∈ S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with h|h
    · exact (Finset.notMem_empty _ h).elim
    · obtain ⟨v,_,hv⟩ := Finset.mem_image.mp h
      exact hv ▸ (hw v).1
  have hm (v : Fin w.1) : (w.2 v).2 ∈ Set.range t := by
    rw [hr]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  filter_upwards [eventually_circleSampleGridBits_eq_marked w.2 t
    (S.orderEmbOfFin rfl).strictMono ht hm] with M ⟨m,hMono,hMax,_,hGrid⟩
  let b : E × Fin (S.card+1) → Bool :=
    fun e => circleSampleMarkedBits w.2 (Fin.snoc (α := fun _ => ℝ) t 1) (.inl e.1,e.2)
  let dth : V × Fin (S.card+1) → Bool :=
    fun e => circleSampleMarkedBits w.2 (Fin.snoc (α := fun _ => ℝ) t 1) (.inr e.1,e.2)
  have hGrid' : graphPoissonSampleOpen w.2 M =
      markedOpen (meshMarkedBits m b) (meshMarkedBits m dth) := by
    unfold graphPoissonSampleOpen
    rw [hGrid]
    rfl
  rw [hGrid']
  exact orderedMeshTwoArm_iff_phase m hMono hMax s d H A B b dth

end TFIMCKG
