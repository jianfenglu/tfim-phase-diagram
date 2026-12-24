module
public import TFIMCKG.OrderedAnnulusLiteralContactMass
public import TFIMCKG.OrderedAnnulusPhysicalAttachment

/-! The p2 event for the measured physical inward support, under
arbitrary extra nonnegative FK wiring. No added wire is tested. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedAnnulusMeasuredWireDeath_trial {G : Type*} [Fintype G]
    (B j M : ℕ) (hB : j≤B) (hj : 0<j)
    (sW dW : G → OrderedAnnulusRectVertex (2*B) (2*B) M)
    (JW : G → ℝ) (hJW : ∀ f,0≤JW f)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool) (k : OrderedAnnulusAmbientOldClass B M w)
    (hv : orderedAnnulusLiteralContactMass B j M hB w k≤1) :
    let s := @orderedRectBondSrc (2*B) (2*B)
    let d := @orderedRectBondDst (2*B) (2*B)
    let R := fun z : OrderedRectSite (2*B) (2*B) => j≤orderedAnnulusSiteRadius (B,B) z
    let L := Quotient.mk (fkClusterSetoid (graphFKSrc s) (graphFKDst d) w)
    let C := orderedAnnulusDyingSupport M (orderedAnnulusCrossBonds s d R)
      (orderedAnnulusMeasuredDeathWindow M s d R L k)
    orderedFKUniformTrial (Sum.elim (graphFKSrc s) sW) (Sum.elim (graphFKDst d) dW)
      (Sum.elim (graphFKCoupling M (fun _ => K) g) JW)
      (C.map (Function.Embedding.inl (β:=G)))
      (fun ω => orderedFKAllValue C false (ω ∘ Sum.inl)) (Real.exp (-2*K)) := by
  intro s d R L C
  let J := graphFKCoupling (V:=OrderedRectSite (2*B) (2*B)) (E:=OrderedRectBond (2*B) (2*B)) M
    (fun _ => K) g
  let Q := Sum.elim J JW
  let C' := C.map (Function.Embedding.inl (β:=G))
  have hQ (e : OrderedAnnulusRectEdge (2*B) (2*B) M ⊕ G) : 0≤Q e := by
    rcases e with e|e
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
    · exact hJW e
  have hEq : (fun ω : OrderedAnnulusRectEdge (2*B) (2*B) M ⊕ G → Bool =>
        orderedFKAllValue C false (ω ∘ Sum.inl)) = orderedFKAllValue C' false := by
    funext ω
    apply propext
    constructor
    · intro h e he
      obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
      exact h f hf
    · intro h e he
      exact h (.inl e) (Finset.mem_map.mpr ⟨e,he,rfl⟩)
  have hMass : ∑ e∈C',Q e = K * orderedAnnulusLiteralContactMass B j M hB w k := by
    rw [show C'=C.map (Function.Embedding.inl (β:=G)) from rfl,Finset.sum_map]
    rw [orderedAnnulusLiteralContactMass_eq_inward B j M hB hj w k]
    exact orderedAnnulusDyingSupport_total M _ _ K g
  change orderedFKUniformTrial (Sum.elim (graphFKSrc s) sW) (Sum.elim (graphFKDst d) dW) Q C'
    (fun ω => orderedFKAllValue C false (ω ∘ Sum.inl)) (Real.exp (-2*K))
  rw [hEq]
  refine orderedFKUniformTrial_lower_rate _ _ _ hQ C' _ ?_ (orderedFKUniformTrial_allClosed _ _ _ hQ C')
  rw [hMass]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hv hK]

end TFIMCKG
