module
public import TFIMCKG.OrderedDyadicPhysicalArms
public import TFIMCKG.OrderedAnnulusPhysicalStopping

/-! Identify the radial arm test with the already formalized marked
phase two-arm event. Outside temporal edges can stay present in
the bridge-masked graph because no path in it exits the square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

private theorem orderedFK_insideMask_iff {E V : Type*}
    (s d : E → V) (R : V → Prop) (a : E → Bool)
    (hStay : ∀ e, a e=true → (R (s e)↔R (d e))) {x y : V} (hx : R x) :
    fkIntrinsicConnected s d a x y ↔
      fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R a) x y := by
  constructor
  · intro h
    have h' : (R x↔R y) ∧ (R x → fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R a) x y) := by
      clear hx
      induction h with
      | refl => exact ⟨Iff.rfl,fun _ => Relation.EqvGen.refl _⟩
      | rel v w hh =>
        obtain ⟨e,he,rfl,rfl⟩ := hh
        refine ⟨hStay e he,fun h => Relation.EqvGen.rel _ _ ⟨e,?_,rfl,rfl⟩⟩
        simp [orderedAnnulusRegionMask,he,h,(hStay e he).mp h]
      | symm _ _ _ ih =>
        exact ⟨ih.1.symm,fun h => Relation.EqvGen.symm _ _ (ih.2 (ih.1.mpr h))⟩
      | trans _ _ _ _ _ ih ih' =>
        exact ⟨ih.1.trans ih'.1,fun h => Relation.EqvGen.trans _ _ _ (ih.2 h) (ih'.2 (ih.1.mp h))⟩
    exact h'.2 hx
  · exact fkIntrinsicConnected_mono (orderedAnnulusRegionMask_le s d R a)

theorem orderedRectMarkedRadius_near {N H : ℕ} {P : Type*}
    (c : ℕ×ℕ) (next : P → P) (e : MarkedEdge (OrderedRectSite N H) (OrderedRectBond N H) P) :
    let q := fun x : OrderedRectSite N H × P => orderedAnnulusSiteRadius c x.1
    q (markedSrc orderedRectBondSrc e)≤q (markedDst orderedRectBondDst next e)+1 ∧
      q (markedDst orderedRectBondDst next e)≤q (markedSrc orderedRectBondSrc e)+1 := by
  intro q
  rcases e with ⟨e,t⟩|⟨u,t⟩
  · exact orderedAnnulusRadius_adjacent c _ _ (orderedRectBond_forward e)
  · exact ⟨Nat.le_succ _,Nat.le_succ _⟩

theorem orderedRectPhaseTwoArm_iff_radial {B L : ℕ} (j : ℕ)
    (a : OrderedRectBond (2*B) (2*B) × Fin (L+1) → Bool)
    (δ : OrderedRectSite (2*B) (2*B) × Fin (L+1) → Bool) :
    let q := fun x : OrderedRectSite (2*B) (2*B) × Fin (L+1) => orderedAnnulusSiteRadius (B,B) x.1
    orderedPhaseTwoArmFailure orderedRectBondSrc orderedRectBondDst (orderedAnnulusSquareMask B j)
      (fun u => orderedAnnulusSiteRadius (B,B) u≤j/2)
      (fun u => orderedAnnulusSiteRadius (B,B) u=j) a δ ↔
    orderedFKRadialTwoArmFailure (markedSrc orderedRectBondSrc)
      (markedDst orderedRectBondDst (fun t : Fin (L+1) => t+1)) q (markedOpen a δ) j := by
  intro q
  let s := markedSrc (P:=Fin (L+1)) (@orderedRectBondSrc (2*B) (2*B))
  let d := markedDst (@orderedRectBondDst (2*B) (2*B)) (fun t : Fin (L+1) => t+1)
  let R := fun u => q u≤j
  let H := orderedAnnulusSquareMask B j
  let a₀ := markedOpen a δ
  let a₁ := markedOpen (maskedMarkedBridge H a) δ
  have hStay (e) (he : a₁ e=true) : R (s e)↔R (d e) := by
    rcases e with ⟨e,t⟩|⟨u,t⟩
    · change (H e && a (e,t))=true at he
      have hs : R (s (.inl (e,t))) ∧ R (d (.inl (e,t))) :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp he).1
      exact iff_of_true hs.1 hs.2
    · rfl
  have hEq : orderedAnnulusRegionMask s d R a₁=orderedAnnulusRegionMask s d R a₀ := by
    funext e
    rcases e with ⟨e,t⟩|⟨u,t⟩
    · by_cases hR : R (s (.inl (e,t))) ∧ R (d (.inl (e,t)))
      · have hH : H e=true := decide_eq_true hR
        simp [orderedAnnulusRegionMask,hR,a₀,a₁,markedOpen,maskedMarkedBridge,hH]
      · simp [orderedAnnulusRegionMask,hR]
    · rfl
  have hPath (x y) (hx : q x≤j/2) :
      fkIntrinsicConnected s d a₁ x y ↔
      fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R a₀) x y := by
    rw [← hEq]
    exact orderedFK_insideMask_iff s d R a₁ hStay (by change q x≤j; omega)
  change orderedGraphTwoArmFailure _ _ (fkIntrinsicConnected s d a₁) (fkIntrinsicConnected s d a₀) ↔ _
  constructor
  · rintro ⟨x,y,u,v,hx,hy,hu,hv,hxy,huv,hNot⟩
    exact ⟨x,u,hx,hu,⟨y,hy,(hPath x y hx).mp hxy⟩,⟨v,hv,(hPath u v hu).mp huv⟩,hNot⟩
  · rintro ⟨x,u,hx,hu,⟨y,hy,hxy⟩,⟨v,hv,huv⟩,hNot⟩
    exact ⟨x,y,u,v,hx,hy,hu,hv,(hPath x y hx).mpr hxy,(hPath u v hu).mpr huv,hNot⟩

end TFIMCKG
