module
public import TFIMCKG.OrderedPinnedRectMeshChart
public import TFIMCKG.OrderedFKIntrinsicEmbedding
public import TFIMCKG.OrderedPoissonStripLimit

/-! Exact literal source strip transport. Neither deleted pin temporal
bonds nor any field edge participates in the resulting physical event. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 1400000

def orderedPinRectCoreMeshVertices (n h M : ℕ) :
    GraphFKVertex (OrderedRectSite n h) M ↪ GraphFKVertex (RectPinVertex n (h+1)) M :=
  ⟨fun z => orderedPinRectMeshVertices n h M (.inl z),
    fun _ _ he => Sum.inl.inj ((orderedPinRectMeshVertices n h M).injective he)⟩

def orderedPinRectCoreMeshEdges (n h M : ℕ) :
    GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M ↪
      GraphFKEdge (RectPinVertex n (h+1)) (RectPinEdge n (h+1)) M :=
  ⟨fun e => orderedPinRectMeshEdges n h M (.inl (.inl e)),
    fun _ _ he => Sum.inl.inj (Sum.inl.inj ((orderedPinRectMeshEdges n h M).injective he))⟩

theorem orderedPinRectCoreMesh_incidence (n h M : ℕ)
    (e : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M) :
    let v := orderedPinRectCoreMeshVertices n h M
    let f := orderedPinRectCoreMeshEdges n h M
    v (graphFKSrc orderedRectBondSrc e) = graphFKSrc rectPinSrc (f e) ∧
      v (graphFKDst orderedRectBondDst e) = graphFKDst rectPinDst (f e) := by
  rcases e with ⟨e,t⟩|⟨x,t⟩
  · exact ⟨Prod.ext (orderedPinRectBonds_inner_incidence n h e).1 rfl,
      Prod.ext (orderedPinRectBonds_inner_incidence n h e).2 rfl⟩
  · exact ⟨rfl,rfl⟩

theorem orderedPinRectCoreMesh_terminal (n h M p : ℕ)
    (z : GraphFKVertex (OrderedRectSite n h) M) :
    rectStripTerminals (p+1) (orderedPinRectCoreMeshVertices n h M z).1 ↔ z.1.2.val = p := by
  change z.1.2.val+1 = p+1 ↔ z.1.2.val = p
  omega

theorem orderedPinRectCoreMesh_terminal_range (n h M p : ℕ) (hp : p ≤ h)
    (z : GraphFKVertex (RectPinVertex n (h+1)) M)
    (hz : rectStripTerminals (p+1) z.1) :
    ∃ x, orderedPinRectCoreMeshVertices n h M x = z := by
  obtain ⟨v,rfl⟩ := (orderedPinRectMeshVertices n h M).surjective z
  rcases v with x|⟨(⟨c,b⟩|⟨b,c⟩),t⟩
  · exact ⟨x,rfl⟩
  · cases b
    · change 0 = p+1 at hz
      omega
    · change h+2 = p+1 at hz
      omega
  · exact False.elim hz

theorem orderedPinRectCoreMesh_mask (n h M p q : ℕ)
    (ω : GraphFKEdge (RectPinVertex n (h+1)) (RectPinEdge n (h+1)) M → Bool)
    (f : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M) :
    maskedGraphMesh (orderedRectStripMask 0 n p q) (ω ∘ orderedPinRectCoreMeshEdges n h M) f =
      maskedGraphMesh (rectPoissonStripMask (p+1) (q+1)) ω (orderedPinRectCoreMeshEdges n h M f) := by
  rcases f with ⟨e,t⟩|⟨z,t⟩
  · have hh := orderedPinRectBonds_inner_incidence n h e
    have hEq : orderedRectStripMask 0 n p q e =
        rectPoissonStripMask (p+1) (q+1) (orderedPinRectBonds n h (.inl (.inl e))) := by
      unfold orderedRectStripMask rectPoissonStripMask
      rw [← hh.1,← hh.2]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      let x := orderedRectBondSrc e
      let y := orderedRectBondDst e
      change (0 ≤ x.1.val ∧ x.1.val ≤ n ∧ p ≤ x.2.val ∧ x.2.val ≤ q) ∧
          (0 ≤ y.1.val ∧ y.1.val ≤ n ∧ p ≤ y.2.val ∧ y.2.val ≤ q) ↔
        (p+1 ≤ x.2.val+1 ∧ x.2.val+1 ≤ q+1) ∧ (p+1 ≤ y.2.val+1 ∧ y.2.val+1 ≤ q+1)
      have hx := x.1.isLt
      have hy := y.1.isLt
      omega
    change (orderedRectStripMask 0 n p q e && ω (orderedPinRectCoreMeshEdges n h M (.inl (e,t)))) =
      (rectPoissonStripMask (p+1) (q+1) (orderedPinRectBonds n h (.inl (.inl e))) &&
        ω (orderedPinRectCoreMeshEdges n h M (.inl (e,t))))
    rw [hEq]
  · rfl

theorem orderedPinRectCoreMesh_active_incident (n h M p q : ℕ) (hq : q ≤ h)
    (ω : GraphFKEdge (RectPinVertex n (h+1)) (RectPinEdge n (h+1)) M → Bool)
    (e : GraphFKEdge (RectPinVertex n (h+1)) (RectPinEdge n (h+1)) M)
    (ho : maskedGraphMesh (rectPoissonStripMask (p+1) (q+1)) ω e = true)
    (hCore : (∃ x, orderedPinRectCoreMeshVertices n h M x = graphFKSrc rectPinSrc e) ∨
             (∃ x, orderedPinRectCoreMeshVertices n h M x = graphFKDst rectPinDst e)) :
    ∃ f, orderedPinRectCoreMeshEdges n h M f = e := by
  let m := orderedPinRectMeshEdges n h M
  let v := orderedPinRectMeshVertices n h M
  obtain ⟨e,rfl⟩ := m.surjective e
  rcases e with ((e|⟨⟨b,c⟩,t⟩)|⟨e,t⟩|⟨e,t⟩)
  · exact ⟨e,rfl⟩
  · have hs := of_decide_eq_true ((Bool.and_eq_true_iff.mp ho).1)
    change rectStripInside (p+1) (q+1) (rectPinSrc (orderedPinRectBonds n h (.inl (.inr (b,c))))) ∧
      rectStripInside (p+1) (q+1) (rectPinDst (orderedPinRectBonds n h (.inl (.inr (b,c))))) at hs
    cases b
    · have h : p+1 ≤ 0 := hs.1.1
      omega
    · have h : h+2 ≤ q+1 := hs.2.2
      omega
  · have hs := of_decide_eq_true ((Bool.and_eq_true_iff.mp ho).1)
    change rectStripInside (p+1) (q+1) (rectPinSrc (orderedPinRectBonds n h (.inr e))) ∧
      rectStripInside (p+1) (q+1) (rectPinDst (orderedPinRectBonds n h (.inr e))) at hs
    exact False.elim hs.1
  · exfalso
    rcases hCore with ⟨z,hz⟩|⟨z,hz⟩
    · change v (.inl z) = v (.inr (e,t)) at hz
      have hc := v.injective hz
      cases hc
    · change v (.inl z) = v (.inr (e,t+1)) at hz
      have hc := v.injective hz
      cases hc

/-- The exact original mesh strip event, when its rows are interior,
is the corresponding physical ghost-free event on the body graph. -/
theorem orderedPinRectCoreMesh_cross_iso (n h M p q : ℕ) (hpq : p ≤ q) (hq : q ≤ h)
    (ω : GraphFKEdge (RectPinVertex n (h+1)) (RectPinEdge n (h+1)) M → Bool) :
    rectIntrinsicCross (p+1) (q+1) ω ↔
      meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst (orderedRectStripMask 0 n p q)
        (fun z => z.2.val = p) (fun z => z.2.val = q) (ω ∘ orderedPinRectCoreMeshEdges n h M) := by
  rw [rectIntrinsicCross_eq_masked (by omega : p+1 ≤ q+1)]
  let v := orderedPinRectCoreMeshVertices n h M
  let e := orderedPinRectCoreMeshEdges n h M
  have hc (x y) := orderedIntrinsicConnected_embedding v e
    (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
    (graphFKSrc rectPinSrc) (graphFKDst rectPinDst)
    (maskedGraphMesh (orderedRectStripMask 0 n p q) (ω ∘ e))
    (maskedGraphMesh (rectPoissonStripMask (p+1) (q+1)) ω)
    (orderedPinRectCoreMesh_incidence n h M) (orderedPinRectCoreMesh_mask n h M p q ω)
    (orderedPinRectCoreMesh_active_incident n h M p q hq ω) x y
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩
    obtain ⟨i,rfl⟩ := orderedPinRectCoreMesh_terminal_range n h M p (hpq.trans hq) x hx
    obtain ⟨j,rfl⟩ := orderedPinRectCoreMesh_terminal_range n h M q hq y hy
    exact ⟨i,j,(orderedPinRectCoreMesh_terminal n h M p i).mp hx,
      (orderedPinRectCoreMesh_terminal n h M q j).mp hy,(hc i j).mpr hxy⟩
  · rintro ⟨x,y,hx,hy,hxy⟩
    exact ⟨v x,v y,(orderedPinRectCoreMesh_terminal n h M p x).mpr hx,
      (orderedPinRectCoreMesh_terminal n h M q y).mpr hy,(hc x y).mp hxy⟩

end TFIMCKG
