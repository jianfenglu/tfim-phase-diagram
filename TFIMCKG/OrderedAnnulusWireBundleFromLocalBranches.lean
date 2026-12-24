module
public import TFIMCKG.OrderedAnnulusLiteralTrialPack
public import TFIMCKG.OrderedAnnulusPhysicalWireStage
public import TFIMCKG.OrderedAnnulusMeasuredWireDeath

/-! Build one actual wired stage bundle from the three local trial
suppliers. The short-death branch is supplied internally from the
same measured length; only the localized joins are inputs. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 1100000

theorem orderedAnnulus_physical_wire_bundle_of_local_joins {G : Type} [Fintype G]
    (B M j width n : ℕ) (sW dW : G → OVS B M) (JW : G → ℝ) (hJW : ∀ f,0≤JW f)
    (hB : j≤B) (hj : 0<j) (hjn : j≤n) (hw₀ : 0<width) (hw : width≤j)
    (K g p : ℝ) (hK : 0≤K) (hg : 0<g) (hp₂ : p≤Real.exp (-2*K))
    (x : OrderedAnnulusPhysicalProfile B M j)
    (len : ℕ) (name : ℕ → OrderedAnnulusPhysicalLabel B M j x) :
    let Reg := orderedAnnulusRegularLabels len name
    let Active := orderedAnnulusSquareActiveAt B M j n x
    let w := orderedAnnulusSquareDecoded B M j x
    let Fit := orderedAnnulusCenteredFit B j hB
    let vol := orderedAnnulusLiteralContactMass B j M hB w
    name 0∈Reg → Reg⊆Active →
    ∀ (SR SL : OrderedAnnulusPhysicalLabel B M j x → Finset (OES B M))
      (PR PL : OrderedAnnulusPhysicalLabel B M j x → (OES B M → Bool) → Prop),
    (∀ k∈Reg, k≠name 0 →
      (∀ e∈SR k, ¬(orderedAnnulusSquareR B M j (orderedAnnulusSquareS B M e) ∧
        orderedAnnulusSquareR B M j (orderedAnnulusSquareD B M e))) ∧
      orderedFKUniformTrial (Sum.elim (orderedAnnulusSquareS B M) sW)
        (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
        ((SR k).map (Function.Embedding.inl (β:=G))) (fun a => PR k (a ∘ Sum.inl)) p ∧
      ∀ a, PR k a →
        orderedAnnulusJoinWitness Fit width w a k (orderedAnnulusRegularParent len name k)) →
    (∀ k∈Active, k∉Reg → 1≤vol k →
      (∀ e∈SL k, ¬(orderedAnnulusSquareR B M j (orderedAnnulusSquareS B M e) ∧
        orderedAnnulusSquareR B M j (orderedAnnulusSquareD B M e))) ∧
      orderedFKUniformTrial (Sum.elim (orderedAnnulusSquareS B M) sW)
        (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
        ((SL k).map (Function.Embedding.inl (β:=G))) (fun a => PL k (a ∘ Sum.inl)) p ∧
      ∀ a, PL k a → ∃ y∈Reg, orderedAnnulusJoinWitness Fit width w a k y) →
    Nonempty (OrderedAnnulusPhysicalWireStageBundle B M j (j-width) n K g p sW dW JW x) := by
  dsimp only
  intro hRoot hSub SR SL PR PL hReg hLong
  let w := orderedAnnulusSquareDecoded B M j x
  let Fit := orderedAnnulusCenteredFit B j hB
  let D (k : OrderedAnnulusPhysicalLabel B M j x) := orderedAnnulusLiteralDeathSupport B j M w k
  let PD (k : OrderedAnnulusPhysicalLabel B M j x) := orderedFKAllValue (D k) false
  let Reg := orderedAnnulusRegularLabels len name
  let Active := orderedAnnulusSquareActiveAt B M j n x
  let vol := orderedAnnulusLiteralContactMass B j M hB w
  let Tests := orderedAnnulusTestLabels Active Reg (name 0)
  let S := orderedAnnulusThreeSet Reg vol SR D SL
  let Y := orderedAnnulusThreeEvent Reg vol PR PD PL
  let src := orderedAnnulusSquareS B M
  let dst := orderedAnnulusSquareD B M
  let J := orderedAnnulusSquareK B M K g
  let R := orderedAnnulusSquareR B M j
  let R' := orderedAnnulusSquareR B M (j-width)
  let Source := orderedAnnulusSquareSource B M n
  let Front := orderedAnnulusSquareFront B M j
  let Front' := orderedAnnulusSquareFront B M (j-width)
  let Death := orderedAnnulusBranchDeath Reg vol
  letI : DecidableEq (OrderedAnnulusPhysicalLabel B M j x) := Classical.decEq _
  have hT : Tests=Active.erase (name 0) :=
    orderedAnnulusTestLabels_eq Active Reg (name 0) hSub hRoot
  have hActive (k) (hk : k∈Tests) : k∈Active ∧ k≠name 0 := by
    rw [hT] at hk
    exact ⟨(Finset.mem_erase.mp hk).2,(Finset.mem_erase.mp hk).1⟩
  let Q := Sum.elim J JW
  have hQ (e : OES B M ⊕ G) : 0≤Q e := by
    rcases e with e|f
    · exact graphFKCoupling_nonneg M _ g hg (fun _ => hK) e
    · exact hJW f
  refine ⟨⟨Tests,S,Y,orderedAnnulusTestLabels_card Active Reg (name 0) hSub hRoot,?_,?_,?_⟩⟩
  · intro k hk e he
    by_cases hr : k∈Reg
    · have he' : e∈SR k := by simpa only [S,orderedAnnulusThreeSet,ite_eq_left hr] using he
      exact (hReg k hr (hActive k hk).2).1 e he'
    · by_cases hs : vol k<1
      · have he' : e∈D k := by simpa only [S,orderedAnnulusThreeSet,ite_eq_right hr,ite_eq_left hs] using he
        exact orderedAnnulusLiteralDeath_fresh B j M w k e he'
      · have he' : e∈SL k := by simpa only [S,orderedAnnulusThreeSet,ite_eq_right hr,ite_eq_right hs] using he
        exact (hLong k (hActive k hk).1 hr (le_of_not_gt hs)).1 e he'
  · intro k hk
    by_cases hr : k∈Reg
    · simpa only [S,Y,orderedAnnulusThreeSet,orderedAnnulusThreeEvent,ite_eq_left hr]
        using (hReg k hr (hActive k hk).2).2.1
    · by_cases hs : vol k<1
      · have hD := orderedAnnulusMeasuredWireDeath_trial B j M hB hj sW dW JW hJW K g hK hg w k hs.le
        have hLower := orderedFKUniformTrial_lower_rate _ _ Q hQ _ _ hp₂ hD
        have hLp : orderedFKUniformTrial (Sum.elim src sW) (Sum.elim dst dW) Q
            ((D k).map (Function.Embedding.inl (β:=G))) (fun a => PD k (a ∘ Sum.inl)) p := by
          convert hLower using 2 <;> rfl
        simpa only [S,Y,orderedAnnulusThreeSet,orderedAnnulusThreeEvent,ite_eq_right hr,ite_eq_left hs]
          using hLp
      · simpa only [S,Y,orderedAnnulusThreeSet,orderedAnnulusThreeEvent,ite_eq_right hr,ite_eq_right hs]
          using (hLong k (hActive k hk).1 hr (le_of_not_gt hs)).2.1
  · intro a hRecord
    let Connect k k' := orderedAnnulusJoinWitness Fit width w a k k'
    have hReg' (k) (hk : k∈Tests) (hr : k∈Reg) (hy : PR k a) :
        Connect k (orderedAnnulusRegularParent len name k) := (hReg k hr (hActive k hk).2).2.2 a hy
    have hLong' (k) (hk : k∈Tests) (hr : k∉Reg) (hy : PL k a ∧ 1≤vol k) :
        ∃ y∈Reg, Connect k y := (hLong k (hActive k hk).1 hr hy.2).2.2 a hy.1
    have hNoRoot : name 0∉Tests := fun hh => (hActive _ hh).2 rfl
    obtain ⟨parent,hParent⟩ := orderedAnnulus_parents_of_three_types len name Tests hNoRoot
      (fun k => PR k a) (fun k => PL k a ∧ 1≤vol k) Connect hReg' hLong'
    have hV : orderedAnnulusRegionMask src dst R a=w := by
      have h := orderedAnnulusSquareDecoded_actual B M j a
      rw [hRecord] at h
      exact h.symm
    have hOld : ∀ u, Source u → R u := by
      intro u hu
      change orderedAnnulusSiteRadius (B,B) u.1=n at hu
      change j≤orderedAnnulusSiteRadius (B,B) u.1
      rwa [hu]
    have hNew : ∀ u, Front' u → ¬R u := by
      intro u hu
      have hMem : u.1∈orderedAnnulusFrontierSites (2*B) (2*B) (B,B) (j-width) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
      have h := orderedAnnulusFrontierSites_radius hMem
      change ¬j≤orderedAnnulusSiteRadius (B,B) u.1
      rw [h]
      omega
    have hM : ∀ u, R u → R' u := fun _ hu => (Nat.sub_le ..).trans hu
    have hCross : ∀ e u v, a e=true → R u → ¬R v →
        ((src e=u ∧ dst e=v) ∨ (dst e=u ∧ src e=v)) → Front u := by
      intro e u v _ hu hv he
      exact orderedAnnulus_square_cross_noncorner (B,B) j e u v hu (Nat.lt_of_not_ge hv) he
    have hD (k) (hk : k∈Tests) (hy : Y k a) (hd : Death k) :
        ∃ z, R z ∧ Quotient.mk (fkClusterSetoid src dst w) z=k ∧
          ∀ e u v, R u → ¬R v → ((src e=u ∧ dst e=v) ∨ (dst e=u ∧ src e=v)) →
            fkIntrinsicConnected src dst w z u → a e=false := by
      have hPD : PD k a := by
        simpa only [Y,orderedAnnulusThreeEvent,ite_eq_right hd.1,ite_eq_left hd.2] using hy
      obtain ⟨z,_,hZ,_,_,hk'⟩ := (orderedAnnulusActiveLabels_mem src dst w Source Front k).mp (hActive k hk).1
      refine ⟨z,hOld _ hZ,hk',?_⟩
      intro e u v hu hv he hConn
      exact orderedAnnulusLiteralDeath_first B j M w a k hPD e u v hu hv he
        ((Quotient.sound hConn).symm.trans hk')
    have hJoin (k) (hk : k∈Tests) (hy : Y k a) (hd : ¬Death k) :
        parent k∈Active ∧ orderedAnnulusWholeRank len name (parent k)<orderedAnnulusWholeRank len name k ∧
          Connect k (parent k) := by
      have hO : (if k∈Reg then PR k a else PL k a ∧ 1≤vol k) := by
        by_cases hRk : k∈Reg
        · rw [ite_eq_left hRk]
          simpa only [Y,orderedAnnulusThreeEvent,ite_eq_left hRk] using hy
        · have hVol : ¬vol k<1 := fun hh => hd ⟨hRk,hh⟩
          rw [ite_eq_right hRk]
          exact ⟨by simpa only [Y,orderedAnnulusThreeEvent,ite_eq_right hRk,ite_eq_right hVol] using hy,
            le_of_not_gt hVol⟩
      obtain ⟨hp',hRank,hConn⟩ := hParent k hk hO
      exact ⟨hSub hp',hRank,hConn⟩
    exact orderedAnnulus_test_forest_drop src dst R R' hM a w hV Source Front Front'
      hOld hNew hCross Tests (fun k hk => (hActive k hk).1) Death (fun k => Y k a) parent
      (orderedAnnulusWholeRank len name) hJoin hD

end TFIMCKG
