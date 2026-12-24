module
public import TFIMCKG.OrderedAnnulusLiteralTrialPack
public import TFIMCKG.OrderedAnnulusAmbientWireAttachment
public import TFIMCKG.OrderedAnnulusWireProjection

/-! Wire-compatible physical p3 attachment: the tested event selects
one realized regular parent from the union over actual positive contacts. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

/-- For a large nonregular old label, the single p3 event is the
union of the localized tests at all its actual positive contacts.
There is no choice of one child-parent pair before observing which
patch succeeds. -/
theorem orderedAnnulusLiteralWireLarge_from_patch_family {B j M width d R D : ℕ}
    {G : Type} [Fintype G] (sW dW : G → OVS B M) (JW : G → ℝ) (hJW : ∀ f,0≤JW f)
    (hB : j≤B) (hR : 2*R<2*j) (hRd : D+width+d≤R)
    (K g b ζ : ℝ) (hK : 0≤K) (hg : 0<g) (hb₀ : 0≤b) (hb : b≤1) (hζ : 0≤ζ)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (k : OrderedAnnulusAmbientOldClass B M w)
    (Reg : Finset (OrderedAnnulusAmbientOldClass B M w))
    (hv : 1≤orderedAnnulusLiteralContactMass B j M hB w k)
    (l : Fin (2*(4*j)) → ℕ) (parent : Fin (2*(4*j)) → OrderedAnnulusAmbientOldClass B M w)
    (hl : ∀ i, l i≤D)
    (hp : ∀ i∈orderedAnnulusPositiveContacts B j M hB w k, parent i∈Reg) :
    let F := orderedAnnulusCenteredFit B j hB
    let v := fun i : Fin (2*(4*j)) => orderedAnnulusMeasuredVolume F w i.val k
    let I := orderedAnnulusPositiveContacts B j M hB w k
    (∀ i∈I, Nonempty (OrderedAnnulusMeasuredJoinTrial F w width i.val (l i) d K g
      (b*v i*Real.exp (-ζ*(l i:ℝ))) k (parent i))) →
    ∃ (S : Finset (OES B M)) (P : (OES B M → Bool) → Prop),
      (∀ e∈S, ¬(orderedAnnulusSquareR B M j (orderedAnnulusSquareS B M e) ∧
        orderedAnnulusSquareR B M j (orderedAnnulusSquareD B M e))) ∧
      orderedFKUniformTrial (Sum.elim (orderedAnnulusSquareS B M) sW)
        (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
        (S.map (Function.Embedding.inl (β:=G))) (fun a => P (a ∘ Sum.inl))
        (1-Real.exp (-(b*Real.exp (-ζ*(D:ℝ)))/((2*(2*(2*R)+1):ℕ):ℝ))) ∧
      ∀ a, P a → ∃ k'∈Reg, orderedAnnulusJoinWitness F width w a k k' := by
  dsimp only
  intro hJ
  let F := orderedAnnulusCenteredFit B j hB
  let I := orderedAnnulusPositiveContacts B j M hB w k
  let v := fun i : Fin (2*(4*j)) => orderedAnnulusMeasuredVolume F w i.val k
  let C (i : Fin (2*(4*j))) : Finset (OrderedSquareMeshEdge j M) :=
    if hi : i∈I then (hJ i hi).some.support else ∅
  let P (i : Fin (2*(4*j))) (a : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool) : Prop :=
    if hi : i∈I then (hJ i hi).some.event a else False
  let S := I.biUnion (fun i => (C i).map (orderedAnnulusAmbientBonds M F))
  have hP (i) (hi : i∈I) : P i = (hJ i hi).some.event := by
    funext a
    simp only [P,dite_eq_left hi]
  have hC (i) (hi : i∈I) : C i = (hJ i hi).some.support := by simp only [C,dite_eq_left hi]
  have hMass : 1≤∑ i∈I,v i := by
    rw [← orderedAnnulusLiteralContactMass_eq_positive B j M hB w k]
    exact hv
  have hVol (i : Fin (2*(4*j))) : v i∈Set.Icc 0 1 :=
    orderedAnnulusClockVolume_mem_Icc M _ i.val k
  let f := orderedAnnulusAmbientBonds M F
  let incl : OES B M ↪ OES B M ⊕ G := Function.Embedding.inl
  let PW (i) (a : OES B M ⊕ G → Bool) := P i (a ∘ Sum.inl)
  have hJoinMap (i : Fin (2*(4*j))) : (C i).map (f.trans incl) = ((C i).map f).map incl :=
    (Finset.map_map f incl (C i)).symm
  have hTrial := orderedAnnulusAmbientWire_attachmentLarge F sW dW JW hJW hR K g hK hg I C PW l
    (fun i => (Nat.add_le_add_right (Nat.add_le_add_right (hl i) width) d).trans hRd)
    (fun i _ => hl i)
    (by
      intro i
      by_cases hi : i∈I
      · rw [hC i hi]
        exact (hJ i hi).some.footprint
      · simp [C,hi])
    b ζ hb₀ hζ v (fun i _ => (hVol i).1) hMass
    (by
      intro i hi
      change orderedFKEventSupport ((C i).map (f.trans incl)) (PW i)
      rw [hJoinMap]
      unfold PW
      rw [hC i hi,hP i hi]
      exact orderedFKWirePhysical_support _ _ (hJ i hi).some.measured)
    (by
      intro i hi
      have hE : Real.exp (-ζ*(D:ℝ))≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hζ) (by positivity))
      have hB' : b*Real.exp (-ζ*(D:ℝ))≤1 := by
        exact (mul_le_mul_of_nonneg_left hE hb₀).trans (by simpa only [mul_one] using hb)
      exact (mul_le_mul_of_nonneg_right hB' (hVol i).1).trans (by simpa using (hVol i).2))
    (by
      intro i hi
      change orderedFKUniformTrial (Sum.elim (orderedAnnulusSquareS B M) sW)
        (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
        ((C i).map (f.trans incl)) (PW i) _
      rw [hJoinMap]
      unfold PW
      rw [hC i hi,hP i hi]
      exact (hJ i hi).some.wireTrial sW dW JW hJW)
  have hS : (S.map incl) = I.biUnion (fun i => (C i).map (f.trans incl)) := by
    ext e
    constructor
    · intro h
      obtain ⟨e₀,he₀,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨i,hi,hei⟩ := Finset.mem_biUnion.mp he₀
      apply Finset.mem_biUnion.mpr
      refine ⟨i,hi,?_⟩
      rw [hJoinMap]
      exact Finset.mem_map.mpr ⟨e₀,hei,rfl⟩
    · intro h
      obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp h
      rw [hJoinMap] at he
      obtain ⟨e₀,hei,rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_map.mpr ⟨e₀,Finset.mem_biUnion.mpr ⟨i,hi,hei⟩,rfl⟩
  refine ⟨S,orderedAnnulusAttachSuccess I P,?_,?_,?_⟩
  rotate_left
  · change orderedFKUniformTrial (Sum.elim (orderedAnnulusSquareS B M) sW)
      (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
      (S.map incl) (orderedAnnulusAttachSuccess I PW) _
    rw [hS]
    exact hTrial
  rotate_right
  · intro e he
    obtain ⟨i,hi,hs⟩ := Finset.mem_biUnion.mp he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hs
    rw [hC i hi] at hf
    have hf₀ := (hJ i hi).some.fresh f hf
    obtain ⟨h₁,h₂⟩ := orderedAnnulusAmbient_incidence M F f
    intro he
    change j≤orderedAnnulusSiteRadius (B,B) (graphFKSrc orderedRectBondSrc (orderedAnnulusAmbientBonds M F f)).1 ∧
      j≤orderedAnnulusSiteRadius (B,B) (graphFKDst orderedRectBondDst (orderedAnnulusAmbientBonds M F f)).1 at he
    rw [← h₁,← h₂,orderedAnnulusAmbient_radius,orderedAnnulusAmbient_radius] at he
    apply hf₀
    change ¬orderedAnnulusSpatialInterior (graphFKSrc orderedRectBondSrc f).1 ∧
      ¬orderedAnnulusSpatialInterior (graphFKDst orderedRectBondDst f).1
    rw [orderedAnnulusLocalInterior_radius_lt,orderedAnnulusLocalInterior_radius_lt]
    exact ⟨Nat.not_lt_of_ge he.1,Nat.not_lt_of_ge he.2⟩
  · intro a ha
    obtain ⟨i,hi,hq⟩ := ha
    rw [hP i hi] at hq
    exact ⟨parent i,hp i hi,(hJ i hi).some.connects a hq⟩

end TFIMCKG
