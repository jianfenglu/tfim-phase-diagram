module
public import TFIMCKG.OrderedAnnulusAttachTrial

/-! The large-contact branch is one literal test of attachment,
with the exact finite-color coefficient. A realized success supplies
one regular parent, regardless of how many patches succeed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
local instance (priority := high) orderedAnnulusAttachAmbientDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedAnnulusAmbient_attachmentLarge {N H cx cy j M w d R D : ℕ}
    (fit : OrderedAnnulusFit N H cx cy j) (hR : 2*R<2*j) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (I : Finset (Fin (2*(4*j)))) (S : Fin (2*(4*j)) → Finset (OrderedSquareMeshEdge j M))
    (B : Fin (2*(4*j)) → (OrderedAnnulusRectEdge N H M → Bool) → Prop)
    (len : Fin (2*(4*j)) → ℕ)
    (hLen : ∀ i, len i+w+d≤R) (hBound : ∀ i∈I, len i≤D)
    (hFoot : ∀ i, S i ⊆ orderedAnnulusFootprintEdges j M w i.val (len i) d)
    (b₀ ζ : ℝ) (hb₀ : 0≤b₀) (hζ : 0≤ζ)
    (v : Fin (2*(4*j)) → ℝ) (hv₀ : ∀ i∈I, 0≤v i)
    (hContact : 1 ≤ ∑ i ∈ I,v i) :
    let C := fun i => (S i).map (orderedAnnulusAmbientBonds M fit)
    let s := graphFKSrc (M:=M) (@orderedRectBondSrc N H)
    let t := graphFKDst (M:=M) (@orderedRectBondDst N H)
    let k := graphFKCoupling (V:=OrderedRectSite N H) (E:=OrderedRectBond N H) M (fun _ => K) g
    (∀ i∈I, orderedFKEventSupport (C i) (B i)) →
    (∀ i∈I, (b₀*Real.exp (-ζ*(D:ℝ)))*v i≤1) →
    (∀ i∈I, orderedFKUniformTrial s t k (C i) (B i) (b₀*v i*Real.exp (-ζ*(len i:ℝ)))) →
    orderedFKUniformTrial s t k (I.biUnion C) (orderedAnnulusAttachSuccess I B)
      (1-Real.exp (-(b₀*Real.exp (-ζ*(D:ℝ)))/((2*(2*(2*R)+1):ℕ):ℝ))) := by
  dsimp only
  intro hS hP hTrial
  apply orderedAnnulusAttach_trial_of_failure
  intro A hA
  have h := orderedAnnulusAmbientAttachments_failure_le fit hR K g hK hg A I S B len hLen hBound hFoot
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
    · exact fkFreeBondMarginal_nonneg _ _ _ (graphFKCoupling_nonneg M _ g hg (fun _ => hK)) ω
    · exact le_rfl

end TFIMCKG
