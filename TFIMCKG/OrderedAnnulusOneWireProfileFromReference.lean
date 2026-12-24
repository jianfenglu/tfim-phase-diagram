module
public import TFIMCKG.OrderedAnnulusWireBundleFromLocalBranches
public import TFIMCKG.OrderedAnnulusLiteralWireAttachment
public import TFIMCKG.OrderedAnnulusNamedJoinSupplier

/-! One literal old-good profile yields the fixed-wire physical p1/p2/p3 bundle,
conditional on the single named-pair join supplier from a fixed
reference crossing and the explicit three calibrated rates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 1300000

theorem orderedAnnulus_wire_bundle_of_named_supplier {G : Type} [Fintype G]
    (B M j width n a D d R : ℕ) (sW dW : G → OVS B M) (JW : G → ℝ) (hJW : ∀ f,0≤JW f)
    (hB : j≤B) (hj : 0<j) (hjn : j<n) (hw₀ : 0<width) (hw : width≤j)
    (ha : 0<a) (haJ : a+1≤2*j) (haD : 2*a≤D)
    (hR : 2*R<2*j) (hRD : D+width+d≤R)
    (K g p b ζ u : ℝ) (hK : 0≤K) (hg : 0<g) (hb₀ : 0≤b) (hb : b≤1) (hζ : 0≤ζ)
    (hu₀ : 0≤u) (hu : u≤1)
    (hp₁ : p≤b*u*u*Real.exp (-ζ*(D:ℝ))) (hp₂ : p≤Real.exp (-2*K))
    (hp₃ : p≤1-Real.exp (-(b*Real.exp (-ζ*(D:ℝ)))/((2*(2*(2*R)+1):ℕ):ℝ)))
    (x : OrderedAnnulusPhysicalProfile B M j)
    (hx : orderedAnnulusSquareGoodAt B M j n a hB x)
    (de : ℕ × OrderedAnnulusPhysicalLabel B M j x)
    (hSupply : OrderedAnnulusNamedJoinSupplier (orderedAnnulusCenteredFit B j hB)
      (orderedAnnulusSquareDecoded B M j x) width d D K g b ζ) :
    Nonempty (OrderedAnnulusPhysicalWireStageBundle B M j (j-width) n K g p sW dW JW x) := by
  let w := orderedAnnulusSquareDecoded B M j x
  let Fit := orderedAnnulusCenteredFit B j hB
  let L := orderedAnnulusAmbientClockLabels Fit w
  let Active := orderedAnnulusSquareActiveAt B M j n x
  let C := orderedAnnulusMeasuredList j M L Active u
  let len := (orderedAnnulusSortedContacts C).length
  let name := fun i => (orderedAnnulusContactAt C de i).2
  let Reg := orderedAnnulusRegularLabels len name
  let Old := OrderedAnnulusPhysicalLabel B M j x
  letI : DecidableEq Old := Classical.decEq _
  let s := orderedAnnulusSquareS B M
  let t := orderedAnnulusSquareD B M
  let kappa := orderedAnnulusSquareK B M K g
  let vol := orderedAnnulusLiteralContactMass B j M hB w
  let Fresh (S : Finset (OES B M)) := ∀ e∈S,
    ¬(orderedAnnulusSquareR B M j (s e) ∧ orderedAnnulusSquareR B M j (t e))
  let S' := Sum.elim s sW
  let T' := Sum.elim t dW
  let Q := Sum.elim kappa JW
  let incl : OES B M ↪ OES B M ⊕ G := Function.Embedding.inl
  have hQ (e : OES B M ⊕ G) : 0≤Q e := by
    rcases e with e|f
    · exact graphFKCoupling_nonneg M _ g hg (fun _ => hK) e
    · exact hJW f
  have hGood := orderedAnnulusGoodAt_fullWindows B M j n a hB hjn ha x hx
  obtain ⟨hRoot,hSub,_⟩ := orderedAnnulusMeasured_tests_card j a M ha haJ u hu L Active de hGood
  have hRProv (c : Old) : ∃ (S : Finset (OES B M)) (P : (OES B M → Bool) → Prop),
      c∈Reg → c≠name 0 →
      Fresh S ∧ orderedFKUniformTrial S' T' Q (S.map incl) (fun a => P (a ∘ Sum.inl)) p ∧
        ∀ a, P a → orderedAnnulusJoinWitness Fit width w a c (orderedAnnulusRegularParent len name c) := by
    by_cases hRk : c∈Reg ∧ c≠name 0
    · obtain ⟨p₀,l,hp₀,hl,hp,hq,hv₀,hv₁,hNe⟩ :=
        orderedAnnulus_measured_regular_pair j a M ha haJ L Active u hu de hGood c hRk.1 hRk.2
      let parent := orderedAnnulusRegularParent len name c
      obtain ⟨J⟩ := hSupply p₀ l (hl.trans haD) hp hq parent c hNe
      have hE : Real.exp (-ζ*(D:ℝ)) ≤ Real.exp (-ζ*(l:ℝ)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (by exact_mod_cast hl.trans haD) (neg_nonpos.mpr hζ)
      have hVol (u₁ u₂ : ℝ) (hu₁ : u≤u₁) (hu₂ : u≤u₂) :
          b*u*u*Real.exp (-ζ*(D:ℝ))≤b*u₁*u₂*Real.exp (-ζ*(l:ℝ)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hu₁ hb₀) hu₂ hu₀ (mul_nonneg hb₀ (hu₀.trans hu₁)))
          hE (Real.exp_nonneg _) (mul_nonneg (mul_nonneg hb₀ (hu₀.trans hu₁)) (hu₀.trans hu₂))
      refine ⟨J.support.map (orderedAnnulusAmbientBonds M Fit),J.event,fun _ _ =>
        ⟨orderedAnnulusMeasuredJoin_fresh_ambient J,
          orderedFKUniformTrial_lower_rate S' T' Q hQ _ _ (hp₁.trans (hVol _ _ hv₀ hv₁))
            (J.wireTrial sW dW JW hJW),?_⟩⟩
      intro a hP
      exact orderedAnnulusJoinWitness_symm Fit w a parent c (J.connects a hP)
    · exact ⟨∅,fun _ => False,fun h h' => (hRk ⟨h,h'⟩).elim⟩
  have hLProv (c : Old) : ∃ (S : Finset (OES B M)) (P : (OES B M → Bool) → Prop),
      c∈Active → c∉Reg → 1≤vol c →
      Fresh S ∧ orderedFKUniformTrial S' T' Q (S.map incl) (fun a => P (a ∘ Sum.inl)) p ∧
        ∀ a, P a → ∃ r∈Reg, orderedAnnulusJoinWitness Fit width w a c r := by
    by_cases hCase : c∈Active ∧ c∉Reg ∧ 1≤vol c
    · let I := orderedAnnulusPositiveContacts B j M hB w c
      have hNR : ¬∃ q,(q,c)∈C := by
        rintro ⟨q,hq⟩
        apply hCase.2.1
        change c∈orderedAnnulusRegularLabels (orderedAnnulusSortedContacts C).length name
        rw [orderedAnnulusMeasuredRegular_eq C de]
        exact Finset.mem_image.mpr ⟨(q,c),hq,rfl⟩
      have hChoose (i : Fin (2*(4*j))) (hi : i∈I) := orderedAnnulusLiteralAttach_choose B j a M hB hj
        ha haJ u hu w Active c i hGood hNR hi
      let l (i : Fin (2*(4*j))) := if hi : i∈I then (hChoose i hi).choose else 0
      let parent (i : Fin (2*(4*j))) : Old :=
        if hi : i∈I then (hChoose i hi).choose_spec.choose else name 0
      have hInfo (i) (hi : i∈I) :
          l i≤2*a ∧ parent i≠c ∧ 0<orderedAnnulusFaceOffset j i.val ∧
          0<orderedAnnulusFaceOffset j (i.val+l i) ∧
          ((i.val+l i)%(8*j),parent i)∈C ∧ orderedAnnulusMeasuredVolume Fit w (i.val+l i) (parent i)=1 := by
        have hLi : l i = (hChoose i hi).choose := dite_eq_left hi
        have hPi : parent i = (hChoose i hi).choose_spec.choose := dite_eq_left hi
        rw [hLi,hPi]
        exact (hChoose i hi).choose_spec.choose_spec
      have hL (i) : l i≤D := by
        by_cases hi : i∈I
        · exact (hInfo i hi).1.trans haD
        · simp [l,hi]
      have hpReg (i) (hi : i∈I) : parent i∈Reg := by
        change parent i∈orderedAnnulusRegularLabels (orderedAnnulusSortedContacts C).length name
        rw [orderedAnnulusMeasuredRegular_eq C de]
        exact Finset.mem_image.mpr ⟨_,(hInfo i hi).2.2.2.2.1,rfl⟩
      have hJ (i) (hi : i∈I) :
          Nonempty (OrderedAnnulusMeasuredJoinTrial Fit w width i.val (l i) d K g
            (b*orderedAnnulusMeasuredVolume Fit w i.val c*Real.exp (-ζ*(l i:ℝ))) c (parent i)) := by
        have hc := hInfo i hi
        have hs := hSupply i.val (l i) (hL i) hc.2.2.1 hc.2.2.2.1 c (parent i) hc.2.1.symm
        change Nonempty (OrderedAnnulusMeasuredJoinTrial Fit w width i.val (l i) d K g
          (b*orderedAnnulusMeasuredVolume Fit w i.val c*
            orderedAnnulusMeasuredVolume Fit w (i.val+l i) (parent i)*Real.exp (-ζ*(l i:ℝ))) c (parent i)) at hs
        rwa [hc.2.2.2.2.2,mul_one] at hs
      obtain ⟨S,P,hF,hT,hC⟩ := orderedAnnulusLiteralWireLarge_from_patch_family sW dW JW hJW hB hR hRD
        K g b ζ hK hg hb₀ hb hζ w c Reg hCase.2.2 l parent hL hpReg hJ
      exact ⟨S,P,fun _ _ _ => ⟨hF,orderedFKUniformTrial_lower_rate S' T' Q hQ _ _ hp₃ hT,hC⟩⟩
    · exact ⟨∅,fun _ => False,fun h h' h'' => (hCase ⟨h,h',h''⟩).elim⟩
  choose SR PR hReg using hRProv
  choose SL PL hLong using hLProv
  exact orderedAnnulus_physical_wire_bundle_of_local_joins B M j width n sW dW JW hJW hB hj hjn.le hw₀ hw
    K g p hK hg hp₂ x len name hRoot hSub SR SL PR PL
    (fun c hc hn => hReg c hc hn) (fun c hc hr hv => hLong c hc hr hv)

end TFIMCKG
