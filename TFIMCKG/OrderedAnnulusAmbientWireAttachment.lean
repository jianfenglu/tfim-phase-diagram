module
public import TFIMCKG.OrderedAnnulusAttachTrial

/-! The actual p3 joining-patch color geometry is unchanged by adding
wire edges to the ambient law. The fixed context may read all wires,
but each tested support is the image of physical edges only. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 850000

theorem orderedAnnulusAmbientWireAttachments_failure_le {N H cx cy j M w d R D : ℕ}
    {G : Type*} [Fintype G] (fit : OrderedAnnulusFit N H cx cy j)
    (sW dW : G → OrderedAnnulusRectVertex N H M) (JW : G → ℝ) (hJW : ∀ f,0≤JW f)
    (hR : 2*R < 2*j) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (A : (OrderedAnnulusRectEdge N H M ⊕ G → Bool) → Prop)
    (I : Finset (Fin (2*(4*j)))) (S : Fin (2*(4*j)) → Finset (OrderedSquareMeshEdge j M))
    (B : Fin (2*(4*j)) → (OrderedAnnulusRectEdge N H M ⊕ G → Bool) → Prop)
    (len : Fin (2*(4*j)) → ℕ)
    (hLen : ∀ i, len i+w+d ≤ R)
    (hBound : ∀ i ∈ I, len i ≤ D)
    (hFoot : ∀ i, S i ⊆ orderedAnnulusFootprintEdges j M w i.val (len i) d)
    (b₀ ζ : ℝ) (hb₀ : 0 ≤ b₀) (hζ : 0 ≤ ζ)
    (v : Fin (2*(4*j)) → ℝ) (hv₀ : ∀ i ∈ I, 0 ≤ v i) :
    let C := fun i => (S i).map ((orderedAnnulusAmbientBonds M fit).trans (Function.Embedding.inl (β:=G)))
    let s := Sum.elim (graphFKSrc (M:=M) (@orderedRectBondSrc N H)) sW
    let t := Sum.elim (graphFKDst (M:=M) (@orderedRectBondDst N H)) dW
    let k := Sum.elim (graphFKCoupling (V:=OrderedRectSite N H) (E:=OrderedRectBond N H) M (fun _ => K) g) JW
    (∀ i ∈ I, ∀ e ∈ C i, orderedFKDoesNotRead A e) →
    (∀ i ∈ I, orderedFKEventSupport (C i) (B i)) →
    (∀ i ∈ I, (b₀*Real.exp (-ζ*(D:ℝ)))*v i ≤ 1) →
    (∀ i ∈ I, orderedFKUniformTrial s t k (C i) (B i) (b₀*v i*Real.exp (-ζ*(len i:ℝ)))) →
    orderedFKEventMass s t k (fun ω => A ω ∧ ∀ i ∈ I, ¬B i ω) ≤
    Real.exp (-(b₀*Real.exp (-ζ*(D:ℝ)))*((∑ i ∈ I,v i)/((2*(2*(2*R)+1):ℕ):ℝ))) *
      orderedFKEventMass s t k A := by
  dsimp only
  intro hA hS hP hTrial
  let e := (orderedAnnulusAmbientBonds M fit).trans (Function.Embedding.inl (β:=G))
  let C := fun i => (S i).map e
  let s := Sum.elim (graphFKSrc (M:=M) (@orderedRectBondSrc N H)) sW
  let t := Sum.elim (graphFKDst (M:=M) (@orderedRectBondDst N H)) dW
  let k := Sum.elim (graphFKCoupling (V:=OrderedRectSite N H) (E:=OrderedRectBond N H) M (fun _ => K) g) JW
  let κ := b₀*Real.exp (-ζ*(D:ℝ))
  have hKall (e : OrderedAnnulusRectEdge N H M ⊕ G) : 0≤k e := by
    rcases e with e|e
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
    · exact hJW e
  have hOverlap (i q : Fin (2*(4*j))) (hiq : i.val<q.val)
      (hh : ∃ f,f ∈ C i ∧ f ∈ C q) :
      q.val-i.val ≤ 2*(2*R) ∨ 2*(4*j)-(q.val-i.val) ≤ 2*(2*R) := by
    obtain ⟨f,hf,hf'⟩ := hh
    obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hf
    obtain ⟨b,hb,he'⟩ := Finset.mem_map.mp hf'
    have hab := e.injective (he.trans he'.symm)
    have hfS : a ∈ S q := hab.symm ▸ hb
    have hk := q.isLt
    have h := orderedAnnulusFootprint_overlap_distance hiq (by omega) hR
      (hLen i) (hLen q) ⟨a,hFoot i ha,hFoot q hfS⟩
    omega
  apply orderedAnnulusAttachments_failure_le s t k hKall (by omega : 2*(2*R)<4*j)
    A I C B hOverlap κ (mul_nonneg hb₀ (Real.exp_pos _).le) v hA hS hP
  intro i hi
  apply orderedFKUniformTrial_lower_rate _ _ _ hKall _ _ _ (hTrial i hi)
  have hL : (len i:ℝ) ≤ (D:ℝ) := by exact_mod_cast hBound i hi
  have hExp : Real.exp (-ζ*(D:ℝ)) ≤ Real.exp (-ζ*(len i:ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hL (neg_nonpos.mpr hζ))
  unfold κ
  rw [mul_comm _ (v i),← mul_assoc]
  rw [mul_comm (v i) b₀]
  exact mul_le_mul_of_nonneg_left hExp (mul_nonneg hb₀ (hv₀ i hi))

theorem orderedAnnulusAmbientWire_attachmentLarge {N H cx cy j M w d R D : ℕ}
    {G : Type*} [Fintype G] (fit : OrderedAnnulusFit N H cx cy j)
    (sW dW : G → OrderedAnnulusRectVertex N H M) (JW : G → ℝ) (hJW : ∀ f,0≤JW f) (hR : 2*R<2*j) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (I : Finset (Fin (2*(4*j)))) (S : Fin (2*(4*j)) → Finset (OrderedSquareMeshEdge j M))
    (B : Fin (2*(4*j)) → (OrderedAnnulusRectEdge N H M ⊕ G → Bool) → Prop)
    (len : Fin (2*(4*j)) → ℕ)
    (hLen : ∀ i, len i+w+d≤R) (hBound : ∀ i∈I, len i≤D)
    (hFoot : ∀ i, S i ⊆ orderedAnnulusFootprintEdges j M w i.val (len i) d)
    (b₀ ζ : ℝ) (hb₀ : 0≤b₀) (hζ : 0≤ζ)
    (v : Fin (2*(4*j)) → ℝ) (hv₀ : ∀ i∈I, 0≤v i)
    (hContact : 1 ≤ ∑ i ∈ I,v i) :
    let C := fun i => (S i).map ((orderedAnnulusAmbientBonds M fit).trans (Function.Embedding.inl (β:=G)))
    let s := Sum.elim (graphFKSrc (M:=M) (@orderedRectBondSrc N H)) sW
    let t := Sum.elim (graphFKDst (M:=M) (@orderedRectBondDst N H)) dW
    let k := Sum.elim (graphFKCoupling (V:=OrderedRectSite N H) (E:=OrderedRectBond N H) M (fun _ => K) g) JW
    (∀ i∈I, orderedFKEventSupport (C i) (B i)) →
    (∀ i∈I, (b₀*Real.exp (-ζ*(D:ℝ)))*v i≤1) →
    (∀ i∈I, orderedFKUniformTrial s t k (C i) (B i) (b₀*v i*Real.exp (-ζ*(len i:ℝ)))) →
    orderedFKUniformTrial s t k (I.biUnion C) (orderedAnnulusAttachSuccess I B)
      (1-Real.exp (-(b₀*Real.exp (-ζ*(D:ℝ)))/((2*(2*(2*R)+1):ℕ):ℝ))) := by
  dsimp only
  intro hS hP hTrial
  apply orderedAnnulusAttach_trial_of_failure
  intro A hA
  have h := orderedAnnulusAmbientWireAttachments_failure_le fit sW dW JW hJW hR K g hK hg A I S B len hLen hBound hFoot
    b₀ ζ hb₀ hζ v hv₀ hA hS hP hTrial
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · apply Real.exp_le_exp.mpr
    let den : ℝ := ((2*(2*(2*R)+1):ℕ):ℝ)
    have hd : 0<den := by unfold den; positivity
    have hp := div_le_div_of_nonneg_right hContact hd.le
    have hb := mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr (mul_nonneg hb₀ (Real.exp_nonneg (-ζ*(D:ℝ)))))
    exact hb.trans_eq (by simp only [mul_one_div,den])
  · unfold orderedFKEventMass
    apply Finset.sum_nonneg
    intro ω _
    split
    · refine fkFreeBondMarginal_nonneg _ _ _ (fun e => ?_) ω
      rcases e with e|e
      · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
      · exact hJW e
    · exact le_rfl

end TFIMCKG
