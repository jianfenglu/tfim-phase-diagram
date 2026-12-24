module
public import TFIMCKG.OrderedAnnulusMeasuredJoinPatch
public import TFIMCKG.OrderedAnnulusAmbientWireContact
public import TFIMCKG.OrderedAnnulusAmbientContact
public import TFIMCKG.OrderedAnnulusFootprintEdges

/-! A certified joining test for named labels with the actual
measured inlet windows, fresh support, compact footprint, and a
connection already in the next exposed region on success. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 1000000
local instance (priority := high) orderedAnnulusMeasuredJoinDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

def orderedAnnulusMeasuredVolume {N H cx cy j M : ℕ} (F : OrderedAnnulusFit N H cx cy j)
    (w : OrderedAnnulusRectEdge N H M → Bool) (p : ℕ)
    (k : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)) : ℝ :=
  orderedAnnulusClockVolume M (orderedAnnulusAmbientClockLabels F w) p k

def orderedAnnulusJoinWitness {N H cx cy j M : ℕ} (_F : OrderedAnnulusFit N H cx cy j)
    (width : ℕ) (w a : OrderedAnnulusRectEdge N H M → Bool)
    (k k' : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)) : Prop :=
  ∃ x y : OrderedAnnulusRectVertex N H M,
    Quotient.mk (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w) x=k ∧
    Quotient.mk (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w) y=k' ∧
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedAnnulusRegionMask (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (fun z => j-width≤orderedAnnulusSiteRadius (cx,cy) z.1) a) x y

structure OrderedAnnulusMeasuredJoinTrial {N H cx cy j M : ℕ}
    (fit : OrderedAnnulusFit N H cx cy j) (w : OrderedAnnulusRectEdge N H M → Bool)
    (width p l d : ℕ) (K g rate : ℝ)
    (k k' : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)) where
  support : Finset (OrderedSquareMeshEdge j M)
  event : (OrderedAnnulusRectEdge N H M → Bool) → Prop
  footprint : support ⊆ orderedAnnulusFootprintEdges j M width p l d
  fresh : ∀ e∈support, ¬orderedAnnulusFrontierOld e
  measured : orderedFKEventSupport (support.map (orderedAnnulusAmbientBonds M fit)) event
  trial : orderedFKUniformTrial (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
    (graphFKCoupling M (fun _ => K) g) (support.map (orderedAnnulusAmbientBonds M fit)) event rate
  wireTrial : ∀ {G : Type} [Fintype G]
    (sW dW : G → OrderedAnnulusRectVertex N H M) (JW : G → ℝ) (_hJW : ∀ f,0≤JW f),
    orderedFKUniformTrial (Sum.elim (graphFKSrc orderedRectBondSrc) sW)
      (Sum.elim (graphFKDst orderedRectBondDst) dW) (Sum.elim (graphFKCoupling M (fun _ => K) g) JW)
      ((support.map (orderedAnnulusAmbientBonds M fit)).map (Function.Embedding.inl (β:=G)))
      (fun a => event (a ∘ Sum.inl)) rate
  connects : ∀ a, event a → orderedAnnulusJoinWitness fit width w a k k'

theorem orderedAnnulusMeasuredJoinTrial_make {N H cx cy n h j M width p l pad step y₀ : ℕ}
    (F : OrderedAnnulusFit N H cx cy j)
    (hj : 0<j) (hl : l<2*j) (hp₀ : 0<orderedAnnulusFaceOffset j p) (hp₁ : 0<orderedAnnulusFaceOffset j (p+l))
    (hpad : pad+pad≤2*j) (hstep : 0<step)
    (hy₀ : 0<y₀) (hy : y₀+h<width) (hw₀ : 1<width) (hw : width≤j)
    (x₁ x₂ : Fin (n+1)) (y : Fin (h+1))
    (hStep : x₂.val=x₁.val+step) (hleft : x₁.val<pad) (hright : n<x₁.val+pad)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (w : OrderedAnnulusRectEdge N H M → Bool)
    (k k' : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w))
    (hk : k≠k')
    (r ζ : ℝ) (hζ : 0≤ζ) (hr : Real.exp (-ζ*(step:ℝ))≤r)
    (hRef : r ≤ orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (M:=M) (@orderedRectBondSrc n h))
        (graphFKDst (M:=M) (@orderedRectBondDst n h)) (graphFKCoupling M (fun _ => K) g))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        a' ((x₁,y),0) ((x₂,y),0))) :
    Nonempty (OrderedAnnulusMeasuredJoinTrial F w width p l (pad+step+n) K g
      (orderedAnnulusJoinPrefactor K g ζ width pad step (y₀+y.val) *
        orderedAnnulusMeasuredVolume F w p k * orderedAnnulusMeasuredVolume F w (p+l) k' *
        Real.exp (-ζ*(l:ℝ))) k k') := by
  let I := orderedAnnulusMeasuredEntry F w p k
  let J := orderedAnnulusMeasuredEntry F w (p+l) k'
  let U := orderedAnnulusContactLabelPred F w k
  let T := orderedAnnulusContactLabelPred F w k'
  let q := orderedAnnulusFaceIndex j p
  let q' := orderedAnnulusFaceIndex j (p+l)
  let a := orderedAnnulusFaceOffset j p
  let b := orderedAnnulusFaceOffset j (p+l)
  have ha : a<2*j := Nat.mod_lt _ (by omega)
  have hb : b<2*j := Nat.mod_lt _ (by omega)
  let e := orderedAnnulusInwardBond j q a ha
  let e' := orderedAnnulusInwardBond j q' b hb
  let E₀ := orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e I
  let E₁ := orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e' J
  let d := pad+step+n
  let Z := orderedAnnulusLocalFootprint j width p l d
  let C := orderedAnnulusFreshRead width Z (E₀∪E₁)
  let P (ω : OrderedSquareMeshEdge j M → Bool) :=
    ∃ u v, U u ∧ T v ∧ fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedAnnulusLocalContactMask width Z (E₀∪E₁) ω) u v
  let f := orderedAnnulusAmbientBonds M F
  let P' (ω : OrderedAnnulusRectEdge N H M → Bool) := P (ω∘f)
  have hU : ∀ t∈I, U (orderedAnnulusFaceSite j q a 0,t) := fun t ht =>
    (orderedAnnulusMeasuredEntry_mem F w p k t).mp ht
  have hT : ∀ t∈J, T (orderedAnnulusFaceSite j q' b 0,t) := fun t ht =>
    (orderedAnnulusMeasuredEntry_mem F w (p+l) k' t).mp ht
  have hD : Disjoint E₀ E₁ := orderedAnnulusMeasuredEntry_disjoint F hj hw₀ hw hp₀ hp₁ w k k' hk
  have hTrial := orderedAnnulusContact_ambientTrial F hj hl hp₀ hp₁ hpad hstep hy₀ hy hw₀ hw
    x₁ x₂ y hStep hleft hright K g hK hg U T I J hU hT r ζ hζ hr hRef hD
  have hWindows : E₀∪E₁ ⊆ orderedAnnulusLocalEdges Z := by
    convert orderedAnnulusInwardWindow_subset_footprint (p:=p) (d:=d) hj hl hw₀ hw hy I J using 2
    · congr 1
      exact Subsingleton.elim _ _
    · rfl
  have hF : C ⊆ orderedAnnulusFootprintEdges j M width p l d :=
    orderedAnnulusFreshRead_subset_broad Z _ hWindows
  have hFresh : ∀ f₀∈C, ¬orderedAnnulusFrontierOld f₀ := by
    intro f₀ hf
    rcases (orderedAnnulusFreshRead_mem _ _ _ _).mp hf with h|h
    · exact orderedAnnulusCore_not_old _ _ h
    · rcases Finset.mem_union.mp h with h|h
      · exact orderedAnnulusInwardWindow_not_old hp₀ ha hw₀ hw I f₀ h
      · exact orderedAnnulusInwardWindow_not_old hp₁ hb hw₀ hw J f₀ h
  have hP : orderedFKEventSupport C P := orderedAnnulusLocalContact_freshSupport width Z (E₀∪E₁) U T
  have hSupport : orderedFKEventSupport (C.map f) P' := by
    intro f₀ hf ω c
    apply orderedFKDoesNotRead_agree P Cᶜ (fun e he => hP e (by simpa using he))
    intro e he
    have hMem : e∈C := by simpa using he
    have hNe : f e≠f₀ := fun hh => hf (Finset.mem_map.mpr ⟨e,hMem,hh⟩)
    change (@Function.update _ _ (fun u v => Classical.propDecidable (u=v)) ω f₀ c) (f e)=ω (f e)
    exact @Function.update_of_ne _ _ (fun u v => Classical.propDecidable (u=v)) _ _ hNe c ω
  refine ⟨⟨C,P',hF,hFresh,hSupport,hTrial,?_,?_⟩⟩
  · intro G _ sW dW JW hJW
    rw [Finset.map_map]
    exact orderedAnnulusContact_ambientWireTrial F sW dW JW hJW hj hl hp₀ hp₁ hpad hstep
      hy₀ hy hw₀ hw x₁ x₂ y hStep hleft hright K g hK hg U T I J hU hT r ζ hζ hr hRef hD
  intro ω h
  obtain ⟨u,v,hu,hv,hConn⟩ := h
  refine ⟨orderedAnnulusAmbientSites M F u,orderedAnnulusAmbientSites M F v,hu,hv,?_⟩
  apply orderedAnnulusAmbient_join_next (q:=q) (q':=q') F ha hb hw₀ hw Z I J ω u v
  convert hConn using 2
  ext z
  simp only [Finset.mem_union,E₀,E₁,e,e']

end TFIMCKG
