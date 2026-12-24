module

public import TFIMCKG.OrderedPoissonGraphLimit
public import TFIMCKG.OrderedRectangleCrossing

/-! Poisson-mesh transfer for geometric strip crossings. Retaining
or deleting a spatial edge commutes with the deterministic time
contraction, even when the event queries whole terminal columns. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators NNReal Topology

variable {V E : Type*}

def maskedMarkedBridge {P : Type*} (H : E → Bool) (b : E × P → Bool) : E × P → Bool :=
  fun c => H c.1 && b c

def maskedGraphMesh {M : ℕ} (H : E → Bool) (a : GraphFKEdge V E M → Bool) :
    GraphFKEdge V E M → Bool
  | .inl (e,t) => H e && a (.inl (e,t))
  | .inr z => a (.inr z)

def meshMaskedColumnCross {M : ℕ} (src dst : E → V) (H : E → Bool)
    (A B : V → Prop) (a : GraphFKEdge V E M → Bool) : Prop :=
  ∃ x y : GraphFKVertex V M, A x.1 ∧ B y.1 ∧
    fkIntrinsicConnected (graphFKSrc src) (graphFKDst dst) (maskedGraphMesh H a) x y

def phaseMaskedColumnCross {L : ℕ} (src dst : E → V) (H : E → Bool)
    (A B : V → Prop) (bridge : E × Fin (L+1) → Bool) (death : V × Fin (L+1) → Bool) : Prop :=
  ∃ x y : V × Fin (L+1), A x.1 ∧ B y.1 ∧
    fkIntrinsicConnected (markedSrc src) (markedDst dst (fun i : Fin (L+1) => i+1))
      (markedOpen (maskedMarkedBridge H bridge) death) x y

private theorem meshMarkedBits_masked {L M : ℕ} (m : Fin (L+1) → Fin (M+1))
    (H : E → Bool) (b : E × Fin (L+1) → Bool) :
    meshMarkedBits m (maskedMarkedBridge H b) = maskedMarkedBridge H (meshMarkedBits m b) := by
  funext e
  apply Bool.eq_iff_iff.mpr
  cases h : H e.1 <;> simp [meshMarkedBits,maskedMarkedBridge,h]

private theorem maskedGraphMesh_markedOpen {M : ℕ} (H : E → Bool)
    (b : E × Fin (M+1) → Bool) (d : V × Fin (M+1) → Bool) :
    maskedGraphMesh H (markedOpen b d) = markedOpen (maskedMarkedBridge H b) d := by
  funext e
  rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl

/-- A masked strip crossing between entire columns is a subdivision
invariant. Unlike a fixed seam query, the witness times can be arbitrary
and the open path can move around the temporal circle. -/
theorem meshMaskedColumnCross_iff_phase {L M : ℕ} (m : Fin (L+1) → Fin (M+1))
    (hm : StrictMono m) (hmax : m (Fin.last L) = Fin.last M)
    (src dst : E → V) (H : E → Bool) (A B : V → Prop)
    (bridge : E × Fin (L+1) → Bool) (death : V × Fin (L+1) → Bool) :
    meshMaskedColumnCross src dst H A B
      (markedOpen (meshMarkedBits m bridge) (meshMarkedBits m death)) ↔
    phaseMaskedColumnCross src dst H A B bridge death := by
  have hs : graphFKSrc (M := M) src = markedSrc (P := Fin (M+1)) src := by
    funext e
    rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  have hd : graphFKDst (M := M) dst = markedDst dst (fun i : Fin (M+1) => i+1) := by
    funext e
    rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  unfold meshMaskedColumnCross phaseMaskedColumnCross
  rw [maskedGraphMesh_markedOpen,← meshMarkedBits_masked,hs,hd]
  let Q := meshMarkedEquiv m hm hmax
  constructor
  · rintro ⟨⟨x,t⟩,⟨y,u⟩,ha,hb,h⟩
    exact ⟨(x,(Q.symm t).1),(y,(Q.symm u).1),ha,hb,
      (fkUniformMesh_markedConnected_iff m hm hmax src dst (maskedMarkedBridge H bridge) death x y t u).mp h⟩
  · rintro ⟨⟨x,t⟩,⟨y,u⟩,ha,hb,h⟩
    let t' := Q ⟨t,0⟩
    let u' := Q ⟨u,0⟩
    refine ⟨(x,t'),(y,u'),ha,hb,
      (fkUniformMesh_markedConnected_iff m hm hmax src dst (maskedMarkedBridge H bridge) death x y t' u').mpr ?_⟩
    change fkIntrinsicConnected _ _ _ (x,(Q.symm (Q ⟨t,0⟩)).1) (y,(Q.symm (Q ⟨u,0⟩)).1)
    simpa only [Equiv.symm_apply_apply] using h

variable [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)]

def circleMaskedColumnCross (src dst : E → V) (H : E → Bool) (A B : V → Prop)
    (Q : Finset ℝ) (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) : Prop :=
  let t := Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1
  phaseMaskedColumnCross src dst H A B
    (fun e : E × Fin ((circleGraphTimeSet w Q).card+1) =>
        circleSampleMarkedBits w.2 t (.inl e.1,e.2))
    (fun e : V × Fin ((circleGraphTimeSet w Q).card+1) =>
        circleSampleMarkedBits w.2 t (.inr e.1,e.2))

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] in
private theorem graphPoissonSample_ae_rep_of_support
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1)
    (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) (hw : ∀ i : Fin w.1, (w.2 i).2 ∈ Set.Ico (0:ℝ) 1) :
    let L := (circleGraphTimeSet w Q).card
    let t := Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1
    ∀ᶠ M : ℕ in atTop, ∃ m : Fin (L+1) → Fin (M+1), ∃ _hm : StrictMono m,
      ∃ _hmax : m (Fin.last L) = Fin.last M,
      graphPoissonSampleOpen w.2 M =
        markedOpen (meshMarkedBits m (fun e : E × Fin (L+1) => circleSampleMarkedBits w.2 t (.inl e.1,e.2)))
          (meshMarkedBits m (fun e : V × Fin (L+1) => circleSampleMarkedBits w.2 t (.inr e.1,e.2))) := by
  dsimp only
  let S := circleGraphTimeSet w Q
  let t := circleGraphPhases w Q
  have hsur : Set.range t = S := S.range_orderEmbOfFin rfl
  have ht (i : Fin S.card) : t i ∈ Set.Ico (0:ℝ) 1 := by
    have hi : t i ∈ S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with h|h
    · exact hQ _ h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ hw j
  have hmark (j : Fin w.1) : (w.2 j).2 ∈ Set.range t := by
    rw [hsur]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  filter_upwards [eventually_circleSampleGridBits_eq_marked w.2 t
    (S.orderEmbOfFin rfl).strictMono ht (fun j => hmark j)] with M ⟨m,hm,hmax,_,hgrid⟩
  refine ⟨m,hm,hmax,?_⟩
  unfold graphPoissonSampleOpen
  rw [hgrid]
  rfl

/-- Whole-column strip crossings (so also their failure events) stabilize
on exactly the same common sample as the FK weight. No finite-time
queries stand in for the path event. -/
theorem graphPoissonSample_strip_eventually (src dst : E → V) (H : E → Bool) (A B : V → Prop)
    (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1) :
    ∀ᵐ w ∂markedPoissonCircleLaw r p, ∀ᶠ M : ℕ in atTop,
      meshMaskedColumnCross src dst H A B (graphPoissonSampleOpen w.2 M) ↔
      circleMaskedColumnCross src dst H A B Q w := by
  filter_upwards [markedPoissonCircle_ae_timeSupport r p hp Q] with w hw
  filter_upwards [graphPoissonSample_ae_rep_of_support Q hQ w (fun j => (hw j).1)] with M
    ⟨m,hm,hmax,he⟩
  rw [he]
  exact meshMaskedColumnCross_iff_phase m hm hmax src dst H A B _ _

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] in
private theorem fkIntrinsicConnected_inside_iff (src dst : E → V) (inside : V → Prop)
    (a b : E → Bool) (hsub : ∀ e, b e = true → a e = true)
    (hstay : ∀ e, a e = true → (inside (src e) ↔ inside (dst e)))
    (hint : ∀ e, a e = true → inside (src e) → b e = true)
    {x y : V} (hx : inside x) :
    fkIntrinsicConnected src dst a x y ↔ fkIntrinsicConnected src dst b x y := by
  constructor
  · intro h
    have hh : (inside x ↔ inside y) ∧ (inside x → fkIntrinsicConnected src dst b x y) := by
      clear hx
      induction h with
      | refl => exact ⟨Iff.rfl,fun _ => Relation.EqvGen.refl _⟩
      | rel x y h =>
        obtain ⟨e,he,rfl,rfl⟩ := h
        exact ⟨hstay e he,fun hp => Relation.EqvGen.rel _ _ ⟨e,hint e he hp,rfl,rfl⟩⟩
      | symm x y _ ih =>
        exact ⟨ih.1.symm,fun hp => Relation.EqvGen.symm _ _ (ih.2 (ih.1.mpr hp))⟩
      | trans x y z _ _ ih₁ ih₂ =>
        exact ⟨ih₁.1.trans ih₂.1,fun hp => Relation.EqvGen.trans _ _ _ (ih₁.2 hp) (ih₂.2 (ih₁.1.mp hp))⟩
    exact hh.2 hx
  · clear hx
    intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | rel x y h =>
      obtain ⟨e,he,rfl,rfl⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨e,hsub e he,rfl,rfl⟩
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

def rectStripInside {n h : ℕ} (p q : ℕ) : RectPinVertex n h → Prop
  | .inl (_,y) => p ≤ y.val ∧ y.val ≤ q
  | .inr _ => False

def rectStripTerminals {n h : ℕ} (p : ℕ) : RectPinVertex n h → Prop
  | .inl (_,y) => y.val = p
  | .inr _ => False

def rectPoissonStripMask {n h : ℕ} (p q : ℕ) (e : RectPinEdge n h) : Bool :=
  decide (rectStripInside p q (rectPinSrc e) ∧ rectStripInside p q (rectPinDst e))

/-- The generic geometry is exactly the paper's literal rectangular
strip event. Leaving temporal links on isolated exterior columns
does not introduce paths between any two interior vertices. -/
theorem rectIntrinsicCross_eq_masked {n h M p q : ℕ} (hpq : p ≤ q)
    (a : GraphFKEdge (RectPinVertex n h) (RectPinEdge n h) M → Bool) :
    rectIntrinsicCross p q a ↔
      meshMaskedColumnCross rectPinSrc rectPinDst (rectPoissonStripMask p q)
        (rectStripTerminals p) (rectStripTerminals q) a := by
  let src := graphFKSrc (M := M) (rectPinSrc (n := n) (h := h))
  let dst := graphFKDst (M := M) (rectPinDst (n := n) (h := h))
  let u := maskedGraphMesh (rectPoissonStripMask p q) a
  let v := fkRestrictToStrip src dst (fun z => rectPinHeight z.1) p q (rectNoSideLinks a)
  let I := fun z : GraphFKVertex (RectPinVertex n h) M => rectStripInside p q z.1
  have hsp (e : RectPinEdge n h) (t : Fin (M+1)) : u (.inl (e,t)) = v (.inl (e,t)) := by
    rcases e with (⟨x,j⟩|⟨x,j⟩)|⟨r,j⟩
    · apply Bool.eq_iff_iff.mpr
      simp [u,v,src,dst,maskedGraphMesh,rectPoissonStripMask,rectStripInside,
          fkRestrictToStrip,rectNoSideLinks,graphFKSrc,graphFKDst,rectPinSrc,rectPinDst,rectPinHeight,and_assoc,and_comm]
    · apply Bool.eq_iff_iff.mpr
      simp [u,v,src,dst,maskedGraphMesh,rectPoissonStripMask,rectStripInside,
          fkRestrictToStrip,rectNoSideLinks,graphFKSrc,graphFKDst,rectPinSrc,rectPinDst,rectPinHeight,and_left_comm,and_comm]
    · simp [u,v,src,dst,maskedGraphMesh,rectPoissonStripMask,rectStripInside,
        fkRestrictToStrip,rectNoSideLinks,graphFKSrc,rectPinSrc]
  have hsub (e : GraphFKEdge (RectPinVertex n h) (RectPinEdge n h) M) : v e = true → u e = true := by
    rcases e with ⟨e,t⟩|z
    · rw [hsp]
      exact id
    · intro he
      exact (Bool.and_eq_true_iff.mp he).1
  have hstay (e : GraphFKEdge (RectPinVertex n h) (RectPinEdge n h) M) :
      u e = true → (I (src e) ↔ I (dst e)) := by
    rcases e with ⟨e,t⟩|⟨x,t⟩
    · intro he
      have hh : rectStripInside p q (rectPinSrc e) ∧ rectStripInside p q (rectPinDst e) := by
        simpa [u,maskedGraphMesh,rectPoissonStripMask] using (Bool.and_eq_true_iff.mp he).1
      exact iff_of_true hh.1 hh.2
    · exact fun _ => Iff.rfl
  have hint (e : GraphFKEdge (RectPinVertex n h) (RectPinEdge n h) M) :
      u e = true → I (src e) → v e = true := by
    rcases e with ⟨e,t⟩|⟨x,t⟩
    · rw [hsp]
      exact fun h _ => h
    · rcases x with ⟨x,j⟩|⟨r,j⟩
      · intro ho hi
        have hh : p ≤ j.val ∧ j.val ≤ q := hi
        simp [v,src,dst,fkRestrictToStrip,rectNoSideLinks,graphFKSrc,graphFKDst,rectPinHeight,
          show a (.inr (.inl (x,j),t)) = true from ho,hh.1,hh.2]
      · exact fun _ hi => False.elim hi
  constructor
  · rintro ⟨⟨x,t⟩,⟨y,j⟩,hx,hy,hn⟩
    refine ⟨(.inl x,t),(.inl y,j),hx,hy,?_⟩
    exact (fkIntrinsicConnected_inside_iff src dst I u v hsub hstay hint
      (show I (.inl x,t) by
        change p ≤ x.2.val ∧ x.2.val ≤ q
        rw [show x.2.val = p from hx]
        exact ⟨le_rfl,hpq⟩)).mpr hn
  · rintro ⟨⟨x,t⟩,⟨y,j⟩,hx,hy,hn⟩
    rcases x with x|x
    · rcases y with y|y
      · refine ⟨(x,t),(y,j),hx,hy,?_⟩
        exact (fkIntrinsicConnected_inside_iff src dst I u v hsub hstay hint
          (show I (.inl x,t) by
            change p ≤ x.2.val ∧ x.2.val ≤ q
            rw [show x.2.val = p from hx]
            exact ⟨le_rfl,hpq⟩)).mp hn
      · exact False.elim hy
    · exact False.elim hx

/-- The literal no-crossing event from the side-cut rectangle proof
agrees almost surely, on every sufficiently fine grid, with the event
on the actual continuous-time sample; no pins can act as shortcuts. -/
theorem rectPoissonSample_noCross_eventually (n h a b : ℕ) (hab : a ≤ b)
    [MeasurableSpace (RectPinEdge n h ⊕ RectPinVertex n h)]
    (r : ℝ≥0) (p : RectPinEdge n h ⊕ RectPinVertex n h → ℝ≥0) (hp : ∑ i, p i = 1)
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1) :
    ∀ᵐ w ∂markedPoissonCircleLaw r p, ∀ᶠ M : ℕ in atTop,
      (¬rectIntrinsicCross a b (graphPoissonSampleOpen w.2 M)) ↔
      ¬circleMaskedColumnCross rectPinSrc rectPinDst (rectPoissonStripMask a b)
        (rectStripTerminals a) (rectStripTerminals b) Q w := by
  filter_upwards [graphPoissonSample_strip_eventually rectPinSrc rectPinDst (rectPoissonStripMask a b)
    (rectStripTerminals a) (rectStripTerminals b) r p hp Q hQ] with w hw
  filter_upwards [hw] with M hM
  exact ((rectIntrinsicCross_eq_masked hab (graphPoissonSampleOpen w.2 M)).trans hM).not

end TFIMCKG
