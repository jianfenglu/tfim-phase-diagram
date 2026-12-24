module
public import TFIMCKG.OrderedOffsetBandEmbedding
public import TFIMCKG.OrderedFKDomainEvent
public import TFIMCKG.OrderedPinnedRectFieldLaw

/-! The original side-cut pressure supplies the actual finite-field
probability in the larger collared strip, without changing its event. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 750000

variable {n h N H x₀ y₀ : ℕ}

def orderedRectTranslateMeshSites (M : ℕ) (hx : x₀+n ≤ N) (hy : y₀+h ≤ H) :
    GraphFKVertex (OrderedRectSite n h) M ↪ GraphFKVertex (OrderedRectSite N H) M :=
  (orderedRectTranslateSites hx hy).prodMap (Function.Embedding.refl _)

def orderedRectTranslateMeshBonds (M : ℕ) (hx : x₀+n ≤ N) (hy : y₀+h ≤ H) :
    GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M ↪
      GraphFKEdge (OrderedRectSite N H) (OrderedRectBond N H) M :=
  ((orderedRectTranslateBonds hx hy).prodMap (Function.Embedding.refl _)).sumMap
    (orderedRectTranslateMeshSites M hx hy)

theorem orderedRectTranslateMesh_incidence (M : ℕ) (hx : x₀+n ≤ N) (hy : y₀+h ≤ H)
    (e : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M) :
    let v := orderedRectTranslateMeshSites M hx hy
    let l := orderedRectTranslateMeshBonds M hx hy
    v (graphFKSrc orderedRectBondSrc e) = graphFKSrc orderedRectBondSrc (l e) ∧
      v (graphFKDst orderedRectBondDst e) = graphFKDst orderedRectBondDst (l e) := by
  rcases e with ⟨e,t⟩|⟨z,t⟩
  · exact ⟨Prod.ext (orderedRectTranslate_incidence hx hy e).1 rfl,
      Prod.ext (orderedRectTranslate_incidence hx hy e).2 rfl⟩
  · exact ⟨rfl,rfl⟩

def orderedCollaredTerminal (n N H x₀ y₀ p : ℕ) (z : OrderedRectSite N H) : Prop :=
  z.2.val = y₀+p ∧ x₀ ≤ z.1.val ∧ z.1.val ≤ x₀+n

theorem orderedRectTranslateMesh_terminal (M : ℕ) (hx : x₀+n ≤ N) (hy : y₀+h ≤ H) (p : ℕ)
    (a : GraphFKVertex (OrderedRectSite n h) M) :
    orderedCollaredTerminal n N H x₀ y₀ p (orderedRectTranslateMeshSites M hx hy a).1 ↔
      a.1.2.val = p := by
  have ha := a.1.1.isLt
  change y₀+a.1.2.val = y₀+p ∧ x₀ ≤ x₀+a.1.1.val ∧ x₀+a.1.1.val ≤ x₀+n ↔ _
  omega

theorem orderedRectTranslateMesh_terminal_range (M : ℕ) (hx : x₀+n ≤ N) (hy : y₀+h ≤ H)
    (p : ℕ) (hp : p ≤ h) (z : GraphFKVertex (OrderedRectSite N H) M)
    (hz : orderedCollaredTerminal n N H x₀ y₀ p z.1) :
    ∃ a, orderedRectTranslateMeshSites M hx hy a = z := by
  unfold orderedCollaredTerminal at hz
  let a : OrderedRectSite n h :=
    (⟨z.1.1.val-x₀,by omega⟩,⟨z.1.2.val-y₀,by omega⟩)
  refine ⟨(a,z.2),Prod.ext ?_ rfl⟩
  apply Prod.ext <;> apply Fin.ext
  · change x₀+(z.1.1.val-x₀) = z.1.1.val
    omega
  · change y₀+(z.1.2.val-y₀) = z.1.2.val
    omega

theorem orderedRectTranslateMesh_cross_iso (M : ℕ) (hx : x₀+n ≤ N) (hy : y₀+h ≤ H)
    (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ h)
    (ω : GraphFKEdge (OrderedRectSite N H) (OrderedRectBond N H) M → Bool) :
    meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst (orderedRectStripMask 0 n p q)
      (fun z => z.2.val = p) (fun z => z.2.val = q) (ω ∘ orderedRectTranslateMeshBonds M hx hy) ↔
    meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst (orderedRectStripMask x₀ (x₀+n) (y₀+p) (y₀+q))
      (orderedCollaredTerminal n N H x₀ y₀ p) (orderedCollaredTerminal n N H x₀ y₀ q) ω := by
  let v := orderedRectTranslateMeshSites M hx hy
  let e := orderedRectTranslateMeshBonds M hx hy
  let m := @orderedRectStripMask n h 0 n p q
  let m' := @orderedRectStripMask N H x₀ (x₀+n) (y₀+p) (y₀+q)
  have hmask (f) : maskedGraphMesh m (ω ∘ e) f = maskedGraphMesh m' ω (e f) := by
    rcases f with ⟨f,t⟩|⟨f,t⟩
    · change (m f && ω (e (.inl (f,t)))) = (m' (orderedRectTranslateBonds hx hy f) && ω (e (.inl (f,t))))
      exact congrArg (fun x => x && ω (e (.inl (f,t))))
        (orderedRectTranslate_mask hx hy p q f).symm
    · rfl
  have hOut (f) (hf : maskedGraphMesh m' ω f = true)
      (hc : (∃ x, v x = graphFKSrc orderedRectBondSrc f) ∨ (∃ x, v x = graphFKDst orderedRectBondDst f)) :
      ∃ a, e a = f := by
    rcases f with ⟨j,t⟩|⟨z,t⟩
    · have hw : m' j = true := (Bool.and_eq_true_iff.mp hf).1
      obtain ⟨f,hf⟩ := orderedRectTranslate_active_bonds hx hy p q hq j hw
      exact ⟨.inl (f,t),congrArg (fun l => Sum.inl (l,t)) hf⟩
    · rcases hc with ⟨u,hu⟩|⟨u,hu⟩
      · exact ⟨.inr (u.1,t),congrArg (fun z : GraphFKVertex (OrderedRectSite N H) M => Sum.inr (z.1,t)) hu⟩
      · exact ⟨.inr (u.1,t),congrArg (fun z : GraphFKVertex (OrderedRectSite N H) M => Sum.inr (z.1,t)) hu⟩
  have hc (x y) := orderedIntrinsicConnected_embedding v e
    (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
    (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
    (maskedGraphMesh m (ω ∘ e)) (maskedGraphMesh m' ω)
    (orderedRectTranslateMesh_incidence M hx hy) hmask hOut x y
  constructor
  · rintro ⟨x,y,hx',hy',hxy⟩
    exact ⟨v x,v y,(orderedRectTranslateMesh_terminal M hx hy p x).mpr hx',
      (orderedRectTranslateMesh_terminal M hx hy q y).mpr hy',(hc x y).mp hxy⟩
  · rintro ⟨x,y,hx',hy',hxy⟩
    obtain ⟨u,rfl⟩ := orderedRectTranslateMesh_terminal_range M hx hy p (hpq.trans hq) x hx'
    obtain ⟨v,rfl⟩ := orderedRectTranslateMesh_terminal_range M hx hy q hq y hy'
    exact ⟨u,v,(orderedRectTranslateMesh_terminal M hx hy p u).mp hx',
      (orderedRectTranslateMesh_terminal M hx hy q v).mp hy',(hc u v).mpr hxy⟩

theorem orderedGhostMeshNoCross_eq_freeAverage {V E U : Type*} [Fintype V] [Fintype E] [Fintype U]
    (M : ℕ) (s d : E → V) (line : U → V) (J : E → ℝ) (B : U → ℝ) (g t : ℝ)
    (mask : E → Bool) (P Q : V → Prop) :
    ghostMeshLineNoCross M s d line J B g mask P Q t =
      fkFreeAverage (ghostTrotterSrc s line) (ghostTrotterDst d)
        (ghostTrotterStrength M J g (fun u => t*B u))
        (fun a => if ¬meshMaskedColumnCross s d mask P Q (a ∘ Sum.inl) then 1 else 0) := by
  have hs : Sum.elim (Sum.inl ∘ graphFKSrc (M:=M) s)
      (fun e : U × Fin (M+1) => (Sum.inl (line e.1,e.2) : GhostTrotterVertex V M)) =
      ghostTrotterSrc s line := by funext e; cases e <;> rfl
  have hd : Sum.elim (Sum.inl ∘ graphFKDst (M:=M) d)
      (fun _ : U × Fin (M+1) => (Sum.inr () : GhostTrotterVertex V M)) =
      ghostTrotterDst d := by funext e; cases e <;> rfl
  have hK : fkAddGhostCoupling (graphFKCoupling (V:=V) M J g) (ghostLineMeshDirections M B) t =
      ghostTrotterStrength M J g (fun u => t*B u) := by
    funext e
    rcases e with e|⟨j,k⟩
    · rfl
    · simp [fkAddGhostCoupling,ghostLineMeshDirections,ghostTrotterStrength,mul_div_assoc]
  unfold ghostMeshLineNoCross fkGhostEventProbability fkFreeAverage fkFreePartition
  dsimp only
  rw [hs,hd,hK]
  apply congrArg₂ (· / ·)
  · apply Finset.sum_congr (by ext a; simp)
    intro a _
    by_cases h : meshMaskedColumnCross s d mask P Q (a ∘ Sum.inl) <;> simp [h]
  · apply Finset.sum_congr (by ext a; simp)
    intro a _
    rfl

theorem orderedCollaredMeshNoCross_le_core (M : ℕ) (hx : x₀+n ≤ N) (hy : y₀+h ≤ H)
    (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ h) (K g t : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (ht : 0 ≤ t) :
    ghostMeshLineNoCross M orderedRectBondSrc orderedRectBondDst
      (orderedTwoFieldRows hx (orderedOffsetLowerRow hy) (orderedOffsetUpperRow hy))
      (fun _ => K) (fun _ => 1) g (orderedRectStripMask x₀ (x₀+n) (y₀+p) (y₀+q))
      (orderedCollaredTerminal n N H x₀ y₀ p) (orderedCollaredTerminal n N H x₀ y₀ q) t ≤
    ghostMeshLineNoCross M orderedRectBondSrc orderedRectBondDst (orderedPinRectRow n h)
      (fun _ => K) (fun _ => 1) g (orderedRectStripMask 0 n p q)
      (fun z => z.2.val = p) (fun z => z.2.val = q) t := by
  let line := orderedPinRectRow n h
  let line' := orderedTwoFieldRows hx (orderedOffsetLowerRow hy) (orderedOffsetUpperRow hy)
  let m := @orderedRectStripMask n h 0 n p q
  let m' := @orderedRectStripMask N H x₀ (x₀+n) (y₀+p) (y₀+q)
  let P : OrderedRectSite n h → Prop := fun z => z.2.val = p
  let Q : OrderedRectSite n h → Prop := fun z => z.2.val = q
  let P' := orderedCollaredTerminal n N H x₀ y₀ p
  let Q' := orderedCollaredTerminal n N H x₀ y₀ q
  let ev := (orderedRectTranslateMeshSites M hx hy).sumMap (Function.Embedding.refl Unit)
  let ee := (orderedRectTranslateMeshBonds M hx hy).sumMap
    (Function.Embedding.refl (OrderedFieldRowIndex n × Fin (M+1)))
  let L : (GhostTrotterEdge (OrderedRectSite n h) (OrderedRectBond n h) (OrderedFieldRowIndex n) M → Bool) → ℝ :=
    fun ω => if ¬meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m P Q (ω ∘ Sum.inl) then 1 else 0
  let L' : (GhostTrotterEdge (OrderedRectSite N H) (OrderedRectBond N H) (OrderedFieldRowIndex n) M → Bool) → ℝ :=
    fun ω => if ¬meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m' P' Q' (ω ∘ Sum.inl) then 1 else 0
  have hL (ω) : L' ω = L (ω ∘ ee) := by
    have hh := (orderedRectTranslateMesh_cross_iso M hx hy p q hpq hq (ω ∘ Sum.inl)).not
    exact ite_congr (propext hh.symm) (fun _ => rfl) (fun _ => rfl)
  have hDec : Antitone L := by
    intro a b ha
    have hm : maskedGraphMesh m (a ∘ Sum.inl) ≤ maskedGraphMesh m (b ∘ Sum.inl) := by
      rintro (⟨j,i⟩|⟨j,i⟩)
      · change (m j && a (.inl (.inl (j,i)))) ≤ (m j && b (.inl (.inl (j,i))))
        by_cases hm : m j = true
        · simpa only [hm,Bool.true_and] using ha (.inl (.inl (j,i)))
        · have hf := Bool.eq_false_of_ne_true hm
          simp [hf]
      · exact ha (.inl (.inr (j,i)))
    have ho : meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m P Q (a ∘ Sum.inl) →
        meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m P Q (b ∘ Sum.inl) := by
      rintro ⟨x,y,hx,hy,hc⟩
      exact ⟨x,y,hx,hy,fkIntrinsicConnected_mono hm hc⟩
    unfold L
    by_cases hx : meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m P Q (a ∘ Sum.inl)
    · simp [hx,ho hx]
    · by_cases hy : meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m P Q (b ∘ Sum.inl) <;> simp [hx,hy]
  have hE (e : GhostTrotterEdge (OrderedRectSite n h) (OrderedRectBond n h) (OrderedFieldRowIndex n) M) :
      ev (ghostTrotterSrc orderedRectBondSrc line e) = ghostTrotterSrc orderedRectBondSrc line' (ee e) ∧
      ev (ghostTrotterDst orderedRectBondDst e) = ghostTrotterDst orderedRectBondDst (ee e) := by
    rcases e with e|⟨r,i⟩
    · exact ⟨congrArg Sum.inl (orderedRectTranslateMesh_incidence M hx hy e).1,
        congrArg Sum.inl (orderedRectTranslateMesh_incidence M hx hy e).2⟩
    · exact ⟨congrArg (fun z => Sum.inl (z,i)) (orderedRectTranslate_line hx hy r),rfl⟩
  have hmes := orderedFKAverage_injective_decreasing ev ee
    (ghostTrotterSrc orderedRectBondSrc line) (ghostTrotterDst orderedRectBondDst)
    (ghostTrotterSrc orderedRectBondSrc line') (ghostTrotterDst orderedRectBondDst)
    (ghostTrotterStrength M (fun _ => K) g (fun _ => t*1))
    (ghostTrotterStrength M (fun _ => K) g (fun _ => t*1))
    (fun e => .inl (hE e)) (by rintro ((⟨j,i⟩|⟨j,i⟩)|⟨j,i⟩) <;> rfl)
    (by
      rintro (e|⟨r,i⟩)
      · exact graphFKCoupling_nonneg M _ g hg (fun _ => hK) e
      · exact div_nonneg (mul_nonneg ht zero_le_one) (by positivity))
    L hDec (fun a => by unfold L; split_ifs <;> norm_num)
  simp_rw [← hL] at hmes
  rw [orderedGhostMeshNoCross_eq_freeAverage,orderedGhostMeshNoCross_eq_freeAverage]
  exact hmes

section Continuum
variable [MeasurableSpace ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit))]
variable [MeasurableSingletonClass ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit))]
variable [MeasurableSpace ((OrderedRectBond N H ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite N H ⊕ Unit))]
variable [MeasurableSingletonClass ((OrderedRectBond N H ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite N H ⊕ Unit))]

theorem orderedCollaredNoCross_le_core (hx : x₀+n ≤ N) (hy : y₀+h ≤ H)
    (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ h) (K g t : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (ht : 0 ≤ t) :
    orderedRectFieldNoCross hx (orderedOffsetLowerRow hy) (orderedOffsetUpperRow hy)
      (y₀+p) (y₀+q) K g t hK hg.le ht ≤
    ghostContinuumLineNoCross orderedRectBondSrc orderedRectBondDst (orderedPinRectRow n h)
      (fun _ => K) (fun _ => 1) g (orderedRectStripMask 0 n p q)
      (fun z => z.2.val = p) (fun z => z.2.val = q) t (fun _ => hK) (fun _ => zero_le_one) hg.le ht := by
  unfold orderedRectFieldNoCross
  apply le_of_tendsto_of_tendsto
    (ghostMeshLineNoCross_tendsto_continuum orderedRectBondSrc orderedRectBondDst
      (orderedTwoFieldRows hx (orderedOffsetLowerRow hy) (orderedOffsetUpperRow hy))
      (fun _ => K) (fun _ => 1) g (orderedRectStripMask x₀ (x₀+n) (y₀+p) (y₀+q))
      (orderedCollaredTerminal n N H x₀ y₀ p) (orderedCollaredTerminal n N H x₀ y₀ q) t
      (fun _ => hK) (fun _ => zero_le_one) hg ht)
    (ghostMeshLineNoCross_tendsto_continuum orderedRectBondSrc orderedRectBondDst (orderedPinRectRow n h)
      (fun _ => K) (fun _ => 1) g (orderedRectStripMask 0 n p q)
      (fun z => z.2.val = p) (fun z => z.2.val = q) t (fun _ => hK) (fun _ => zero_le_one) hg ht)
  exact Eventually.of_forall (fun M => orderedCollaredMeshNoCross_le_core M hx hy p q hpq hq K g t hK hg ht)

end Continuum
end TFIMCKG
