module
public import TFIMCKG.OrderedInsetSymConflict
public import TFIMCKG.OrderedInsetIndexBlockDef
public import TFIMCKG.OrderedInsetWaveBarrierData
public import TFIMCKG.OrderedMeasuredSeamIdentification
public import TFIMCKG.OrderedFiniteCutReindex

/-! The normalized measured bit event and the contour extractor
now use exactly the same lower/left neighbor labels. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators

theorem orderedInset_measuredClosed_of_strip_closed
    (L B n o : ℕ) (G : SimpleGraph (Site (n+1))) (i : OrderedRectBond n n)
    (z : SpinConfig (Site L))
    (hE : orderedInsetBondSym n i∈G.edgeSet)
    (hClosed : orderedInsetBondSym n i∉(orderedMeasuredOpenGraph G
      (orderedBlockSpinLabels (orderedMeasuredBlock L B (n+1) o) z)).edgeSet) :
    ¬∃ k : Bool,∀ t,orderedBlockSpinLabels (orderedInsetIndexBlocks L B n o i) z t=some k := by
  rintro ⟨k,h⟩
  apply hClosed
  change G.Adj (orderedRectBondSrc i) (orderedRectBondDst i) at hE
  exact ⟨hE,⟨k,h false,h true⟩⟩

def OrderedTypedSeparatedWave (L : ℕ) (b : Boundary) (K g : ℝ)
    (B n o A : ℕ) (δ : ℝ) : Prop :=
  ∀ T : Finset (OrderedRectBond n n),
    (∀ i∈T,∀ j∈T,i≠j→j∉orderedInsetTypedConflict n A i) →
    ∀ᶠ M : ℕ in atTop,orderedFiniteWaveEventMass L b K g M
      (fun z=>∀ i∈T,¬∃ k : Bool,∀ t,orderedBlockSpinLabels
        (orderedInsetIndexBlocks L B n o i) z t=some k)≤δ^T.card

theorem orderedFiniteWaveEventMass_mono
    (L M : ℕ) (b : Boundary) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (P Q : SpinConfig (Site L)→Prop) (hPQ : ∀ z,P z→Q z) :
    orderedFiniteWaveEventMass L b K g M P≤orderedFiniteWaveEventMass L b K g M Q := by
  let s := @fkTrotterSrc L M b
  let d := @fkTrotterDst L M b
  let J := fkTrotterCoupling (L:=L) (M:=M) (b:=b) K g
  have hJ : ∀ e,0≤J e := fkTrotterCoupling_nonneg hK hg
  have hW (ω : FKTrotterEdge L M b→Bool) (z : FKTrotterVertex L M→Bool) :
      0≤fkJointWeight s d J ω z := by
    unfold fkJointWeight
    split_ifs
    · exact fkBondWeight_nonneg J hJ ω
    · exact le_rfl
  unfold orderedFiniteWaveEventMass fkJointSpinAverage
  apply div_le_div_of_nonneg_right
  · apply Finset.sum_le_sum
    intro z _
    apply Finset.sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_right _ (hW ω z)
    by_cases hP : P (fkTrotterSeam z)
    · simp [hP,hPQ _ hP]
    · by_cases hQ : Q (fkTrotterSeam z) <;> simp [hP,hQ]
  · exact Finset.sum_nonneg fun z _=>Finset.sum_nonneg fun ω _=>hW ω z

theorem orderedFiniteWaveEventMass_empty
    (L M : ℕ) (b : Boundary) (K g : ℝ) :
    orderedFiniteWaveEventMass L b K g M (fun _=>False)=0 := by
  unfold orderedFiniteWaveEventMass fkJointSpinAverage
  simp

def orderedSym2Equiv {α β : Type*} (f : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := Sym2.map f
  invFun := Sym2.map f.symm
  left_inv := by intro x; induction x using Sym2.inductionOn <;> simp
  right_inv := by intro x; induction x using Sym2.inductionOn <;> simp

theorem orderedInset_wave_of_typed
    (L : ℕ) (b : Boundary) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (B w o A : ℕ) (hw : 0<w) (q : ℝ) (hq : 0≤q)
    (hTyped : OrderedTypedSeparatedWave L b K g B (4*w-1) o A (q^(2*(4*A+5)^2))) :
    OrderedInsetWaveBarrierData L b K g B w o q (2*(4*A+5)^2) := by
  have hn : 4*w-1+1=4*w := by omega
  generalize he : 4*w-1=n at hTyped hn
  have hGraph : ∀ axis j,(orderedInsetStripGraph w axis j)≤tfimCutGraph (4*w) .free :=
    fun axis j=>orderedBandInducedGraph_le _ _
  -- Transport the finite square side to its predecessor-plus-one presentation.
  let castV : Site (n+1) ≃ Site (4*w) :=
    Equiv.prodCongr (finCongr hn) (finCongr hn)
  let E := (orderedInsetBondSymEmbedding n).trans ((orderedSym2Equiv castV).toEmbedding)
  let Conf (e : Sym2 (OrderedMeasuredBoard (4*w))) :=
    (orderedInsetSymConflict n A ((orderedSym2Equiv castV).symm e)).map (orderedSym2Equiv castV).toEmbedding
  have hc (e f : Sym2 (Site (n+1))) :
      (orderedSym2Equiv castV) e∈Conf ((orderedSym2Equiv castV) f)↔
        e∈orderedInsetSymConflict n A f := by
    simp [Conf,Finset.mem_map]
  have hx : ∀ i,orderedMeasuredBlock L B (4*w) o (castV (orderedRectBondSrc i)) =
      orderedInsetIndexBlocks L B n o i false := by
    intro i
    ext x
    simp [orderedMeasuredBlock,orderedInsetIndexBlocks,castV]
  have hy : ∀ i,orderedMeasuredBlock L B (4*w) o (castV (orderedRectBondDst i)) =
      orderedInsetIndexBlocks L B n o i true := by
    intro i
    ext x
    simp [orderedMeasuredBlock,orderedInsetIndexBlocks,castV]
  -- A physical edge must have a true neighbor index. Nonedges yield an empty event.
  have hRange (e : Sym2 (OrderedMeasuredBoard (4*w))) :
      e∈(tfimCutGraph (4*w) .free).edgeSet → e∈Set.range E := by
    intro h
    have h' : (orderedSym2Equiv castV).symm e∈(tfimCutGraph (n+1) .free).edgeSet := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        change adjacent .free x y=true at h
        change adjacent .free (castV.symm x) (castV.symm y)=true
        simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h ⊢
        refine ⟨fun he=>h.1 (castV.symm.injective he),?_⟩
        simpa [castV,coordinateNeighbor,Fin.ext_iff] using h.2
    obtain ⟨i,hi⟩ := (orderedInsetBondSym_range_iff n _).mpr h'
    exact ⟨i,(orderedSym2Equiv castV).apply_eq_iff_eq_symm_apply.mpr hi⟩
  refine ⟨Conf,?_,?_,?_,?_⟩
  · intro e
    simpa only [Equiv.apply_symm_apply] using
      (hc ((orderedSym2Equiv castV).symm e) ((orderedSym2Equiv castV).symm e)).mpr
        (orderedInsetSymConflict_self n A _)
  · intro e f
    simpa only [Equiv.apply_symm_apply] using
      ((hc ((orderedSym2Equiv castV).symm e) ((orderedSym2Equiv castV).symm f)).trans
        ((orderedInsetSymConflict_symm n A _ _).trans
          (hc ((orderedSym2Equiv castV).symm f) ((orderedSym2Equiv castV).symm e)).symm))
  · intro e
    unfold Conf
    rw [Finset.card_map]
    exact orderedInsetSymConflict_card n A _
  · intro axis j S hS
    let G := orderedInsetStripGraph w axis j
    let Phy (a : Sym2 (OrderedMeasuredBoard (4*w))) (z : SpinConfig (Site L)) :=
      a∉(orderedMeasuredOpenGraph G (orderedBlockSpinLabels (orderedMeasuredBlock L B (4*w) o) z)).edgeSet
    let Typ (i : OrderedRectBond n n) (z : SpinConfig (Site L)) :=
      ¬∃ k : Bool,∀ t,orderedBlockSpinLabels (orderedInsetIndexBlocks L B n o i) z t=some k
    let weight := fun M=>orderedFiniteWaveEventMass L b K g M
    have hPhysical (a : Sym2 (OrderedMeasuredBoard (4*w))) (h : a∈G.edgeSet) : a∈Set.range E :=
      hRange a (SimpleGraph.edgeSet_mono (hGraph axis j) h)
    have hConflict (i k : OrderedRectBond n n) (h : k∈orderedInsetTypedConflict n A i) :
        E k∈Conf (E i) :=
      (hc (orderedInsetBondSym n k) (orderedInsetBondSym n i)).mpr
        ((orderedInsetSymConflict_image_mem n A i k).mpr h)
    have hLabel (z : SpinConfig (Site L)) (y : Site (4*w)) (i : OrderedRectBond n n) (t : Bool)
        (he : orderedMeasuredBlock L B (4*w) o y=orderedInsetIndexBlocks L B n o i t) :
        orderedBlockSpinLabels (orderedMeasuredBlock L B (4*w) o) z y =
          orderedBlockSpinLabels (orderedInsetIndexBlocks L B n o i) z t := by
      have hm : orderedBlockMagnetization (orderedMeasuredBlock L B (4*w) o) z y =
          orderedBlockMagnetization (orderedInsetIndexBlocks L B n o i) z t := by
        unfold orderedBlockMagnetization
        rw [he]
      by_cases hp : 0<orderedBlockMagnetization (orderedInsetIndexBlocks L B n o i) z t
      · simp [orderedBlockSpinLabels,hm,hp]
      · by_cases hn : orderedBlockMagnetization (orderedInsetIndexBlocks L B n o i) z t<0 <;>
          simp [orderedBlockSpinLabels,hm,hp,hn]
    have hLiteral (i : OrderedRectBond n n) (z : SpinConfig (Site L))
        (hEdge : E i∈G.edgeSet) (hClosed : Phy (E i) z) : Typ i z := by
      rintro ⟨k,hk⟩
      apply hClosed
      have hEdge' : G.Adj (castV (orderedRectBondSrc i)) (castV (orderedRectBondDst i)) := hEdge
      have hs := hk false
      have hd := hk true
      have hs' := (hLabel z (castV (orderedRectBondSrc i)) i false (hx i)).trans hs
      have hd' := (hLabel z (castV (orderedRectBondDst i)) i true (hy i)).trans hd
      exact ⟨hEdge',⟨k,hs',hd'⟩⟩
    have hwMono : ∀ M P Q,(∀ z,P z→Q z)→weight M P≤weight M Q :=
      fun M=>orderedFiniteWaveEventMass_mono L M b K g hK hg
    have hwZero : ∀ M,weight M (fun _=>False)=0 :=
      fun M=>orderedFiniteWaveEventMass_empty L M b K g
    exact orderedCut_reindex_eventually E (orderedInsetTypedConflict n A) Conf (·∈G.edgeSet)
      Phy Typ weight (q^(2*(4*A+5)^2)) (pow_nonneg hq _) hwMono hwZero hPhysical hConflict
      hLiteral hTyped S hS

end TFIMCKG
