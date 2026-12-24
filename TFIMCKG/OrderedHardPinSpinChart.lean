module
public import TFIMCKG.OrderedPinnedEventIsometry
public import TFIMCKG.OrderedWorldlineConstantGhostKernel

/-! Exact normalized finite spin expectations across a physical pin
chart. Positive pin-only weights are retained before cancellation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option linter.style.haveILetI false

section Reindex
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

theorem orderedSpinWeight_incidenceIso (v : V ≃ W) (e : E ≃ F)
    (s d : E→V) (s' d' : F→W) (J : E→ℝ) (K : F→ℝ)
    (hE : orderedIncidenceIso v e s d s' d') (hJ : ∀ i, J i=K (e i))
    (a : V→Bool) (b : W→Bool) (hB : ∀ x,a x=b (v x)) :
    fkSpinWeight s d J a = fkSpinWeight s' d' K b := by
  unfold fkSpinWeight
  apply Fintype.prod_equiv e
  intro i
  rw [hJ i,hB (s i),hB (d i)]
  rcases hE i with ⟨hs,hd⟩|⟨hs,hd⟩
  · rw [hs,hd]
  · rw [hs,hd]
    congr 1
    ring

private theorem orderedAllPlusPinConstraint_iff {T : Type*} (lo hi : Finset T) (a : T→Bool) :
    fkPins lo hi true a ↔ ∀ x,x∈lo ∨ x∈hi → a x=true := by
  constructor
  · rintro ⟨ha,hb⟩ x (h|h)
    · exact ha _ h
    · exact hb _ h
  · intro ha
    exact ⟨fun x hx=>ha x (.inl hx),fun x hx=>ha x (.inr hx)⟩

theorem orderedPinnedExpectation_incidenceIso (v : V ≃ W) (e : E ≃ F)
    (s d : E→V) (s' d' : F→W) (J : E→ℝ) (K : F→ℝ)
    (lo hi : Finset V) (lo' hi' : Finset W)
    (hE : orderedIncidenceIso v e s d s' d') (hJ : ∀ i,J i=K (e i))
    (hP : ∀ x,(x∈lo ∨ x∈hi)↔(v x∈lo' ∨ v x∈hi'))
    (G : (V→Bool)→ℝ) (G' : (W→Bool)→ℝ) (hG : ∀ a,G (a ∘ v)=G' a) :
    fkPinnedExpectation s d lo hi J true G = fkPinnedExpectation s' d' lo' hi' K true G' := by
  let Φ := Equiv.arrowCongr v (Equiv.refl Bool)
  have hp (a : V→Bool) (x : V) : a x=Φ a (v x) := by simp [Φ]
  have hd (a : V→Bool) : fkPins lo hi true a ↔ fkPins lo' hi' true (Φ a) := by
    rw [orderedAllPlusPinConstraint_iff,orderedAllPlusPinConstraint_iff]
    constructor
    · intro H y hy
      obtain ⟨x,rfl⟩ := v.surjective y
      exact (hp a x).symm.trans (H x ((hP x).mpr hy))
    · intro H x hx
      exact (hp a x).trans (H _ ((hP x).mp hx))
  have hw a := orderedSpinWeight_incidenceIso v e s d s' d' J K hE hJ a (Φ a) (hp a)
  have hObs (a : V→Bool) : G a=G' (Φ a) := by
    rw [←hG]
    exact congrArg G (funext (hp a))
  unfold fkPinnedExpectation fkPinnedSpinPartition
  apply congrArg₂ (·/·) <;> apply Fintype.sum_equiv Φ <;> intro a
  · rw [hd,hw,hObs]
  · rw [hd,hw]

end Reindex

private theorem orderedHardPin_sum_pin_unit {A : Type*} [Fintype A] (F : (A⊕Unit→Bool)→ℝ) :
    (∑ σ : A⊕Unit→Bool,if σ (.inr ()) then F σ else 0) =
      ∑ s : A→Bool,F (Sum.elim s (fun _=>true)) := by
  let e := Equiv.sumArrowEquivProdArrow A Unit Bool
  let G (s : (A→Bool)×(Unit→Bool)) : ℝ :=
    if s.2 () then F (Sum.elim s.1 s.2) else 0
  calc
    _ = ∑ r,G r := Fintype.sum_equiv e _ _ (fun σ=>by
      have he : Sum.elim (σ ∘ Sum.inl) (σ ∘ Sum.inr)=σ := by
        funext z
        cases z <;> rfl
      change (if σ (.inr ()) then F σ else 0)=
        (if σ (.inr ()) then F (Sum.elim (σ ∘ Sum.inl) (σ ∘ Sum.inr)) else 0)
      rw [he])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_eq_single (fun _ : Unit=>true)]
      · simp only [G,ite_true]
      · intro b _ hb
        have h : b ()=false := by
          cases he : b () with
          | false => rfl
          | true =>
            exfalso
            apply hb
            funext u
            cases u
            exact he
        simp only [G,h,Bool.false_eq_true,ite_false]
      · simp

private theorem orderedHardPin_fintypeSum {T : Type*} (i₁ i₂ : Fintype T) (f : T→ℝ) :
    (∑ z ∈ @Finset.univ T i₁,f z)=(∑ z ∈ @Finset.univ T i₂,f z) := by
  rw [Subsingleton.elim i₁ i₂]

section Collapse
variable {A P E F : Type*} [Fintype A] [Fintype P] [Fintype E] [Fintype F]

private theorem orderedPinnedShell_sum (G : (A⊕P→Bool)→ℝ) :
    (∑ a : A⊕P→Bool,if ∀ p,a (.inr p)=true then G a else 0) =
    ∑ x : A→Bool,G (Sum.elim x (fun _=>true)) := by
  let Φ := Equiv.sumArrowEquivProdArrow A P Bool
  let H (b : (A→Bool)×(P→Bool)) := if ∀ p,b.2 p=true then G (Sum.elim b.1 b.2) else 0
  calc
    _ = ∑ b,H b := Fintype.sum_equiv Φ _ _ (fun a=>by
      have ha : Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr)=a := by funext x; cases x <;> rfl
      change (if ∀ p,a (.inr p)=true then G a else 0) =
        (if ∀ p,a (.inr p)=true then G (Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr)) else 0)
      rw [ha])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (fun _ : P=>true)]
      · simp [H]
      · intro y _ hy
        have h : ¬ ∀ p,y p=true := fun h=>hy (funext h)
        simp [H,h]
      · simp

theorem orderedAllPlusPinOnly_factor_spin (s d : E ⊕ F→A⊕P) (J : E→ℝ) (B : F→ℝ)
    (hDrop : ∀ f : F,∃ p q : P,s (.inr f)=.inr p ∧ d (.inr f)=.inr q)
    (G : (A→Bool)→ℝ) :
    fkPinnedExpectation s d ∅ (orderedRightPins A P) (Sum.elim J B) true (fun a=>G (a ∘ Sum.inl)) =
    orderedGhostPinnedSpinAverage (orderedRightPinCollapse A P ∘ s ∘ Sum.inl)
      (orderedRightPinCollapse A P ∘ d ∘ Sum.inl) J (.inr ()) (fun a=>G (a ∘ Sum.inl)) := by
  let S := orderedRightPinCollapse A P ∘ s ∘ Sum.inl
  let D := orderedRightPinCollapse A P ∘ d ∘ Sum.inl
  let C := ∏ f,Real.exp (B f)
  have hC : C≠0 := (Finset.prod_pos (fun f _=>Real.exp_pos (B f))).ne'
  let w (a : A→Bool) := fkSpinWeight S D J (Sum.elim a (fun _=>true))
  have hW (a : A→Bool) :
      fkSpinWeight s d (Sum.elim J B) (Sum.elim a (fun _=>true)) = C*w a := by
    unfold fkSpinWeight w
    rw [Fintype.prod_sum_type,mul_comm C]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      have he (x : A⊕P) :
          Sum.elim a (fun _=>true) x = Sum.elim a (fun _ : Unit=>true) (orderedRightPinCollapse A P x) := by
        cases x <;> rfl
      simp only [S,D,Function.comp_apply,Sum.elim_inl,he]
    · apply Finset.prod_congr rfl
      intro f _
      obtain ⟨p,q,hp,hq⟩ := hDrop f
      simp [hp,hq,show spin true=1 by rfl]
  let WL := fkSpinWeight s d (Sum.elim J B)
  let WR := fkSpinWeight S D J
  let Nl (a : A⊕P→Bool) := G (a ∘ Sum.inl)*WL a
  let Nr (a : A⊕Unit→Bool) := G (a ∘ Sum.inl)*WR a
  have hLN := orderedPinnedShell_sum Nl
  have hLD := orderedPinnedShell_sum WL
  have hL : (∑ a : A→Bool,G a * (C*w a))/(∑ a,C*w a) = (∑ a,G a*w a)/(∑ a,w a) := by
    have hNum : (∑ a : A→Bool,G a*(C*w a))= C*∑ a,G a*w a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    rw [hNum,←Finset.mul_sum,mul_div_mul_left _ _ hC]
  have hMid : ((∑ a,if ∀ p : P,a (.inr p)=true then Nl a else 0)/
      (∑ a,if ∀ p : P,a (.inr p)=true then WL a else 0)) =
    ((∑ a,if a (.inr ()) then Nr a else 0)/(∑ a,if a (.inr ()) then WR a else 0)) := by
    refine (congrArg₂ (·/·) hLN hLD).trans (Eq.trans ?_ (congrArg₂ (·/·) (orderedHardPin_sum_pin_unit Nr) (orderedHardPin_sum_pin_unit WR)).symm)
    simp only [Nl,Nr,Function.comp_def,Sum.elim_inl]
    change (∑ a,G a*fkSpinWeight s d (Sum.elim J B) (Sum.elim a (fun _=>true)))/
      (∑ a,fkSpinWeight s d (Sum.elim J B) (Sum.elim a (fun _=>true))) = _
    simp_rw [hW]
    exact hL
  unfold fkPinnedExpectation fkPinnedSpinPartition orderedGhostPinnedSpinAverage
  simp_rw [orderedRightPins_iff]
  refine Eq.trans ?_ (Eq.trans hMid ?_)
  · apply congrArg₂ (·/·)
    · exact orderedHardPin_fintypeSum _ _ (fun a : A⊕P→Bool=>if ∀ p : P,a (.inr p)=true then Nl a else 0)
    · exact orderedHardPin_fintypeSum _ _ (fun a : A⊕P→Bool=>if ∀ p : P,a (.inr p)=true then WL a else 0)
  · apply congrArg₂ (·/·)
    · exact orderedHardPin_fintypeSum _ _ (fun a : A⊕Unit→Bool=>if a (.inr ()) then Nr a else 0)
    · exact orderedHardPin_fintypeSum _ _ (fun a : A⊕Unit→Bool=>if a (.inr ()) then WR a else 0)

end Collapse
end TFIMCKG
