module
public import TFIMCKG.OrderedCanonicalExponentialStrip

/-! Exact all-plus pin collapse on the finite Trotter law, including
summation over all pin-only and zero-strength links. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

variable {A P E F : Type*} [Fintype A] [Fintype P] [Fintype E] [Fintype F]

def orderedRightPins (A P : Type*) [Fintype P] : Finset (A ⊕ P) :=
  Finset.univ.map ⟨Sum.inr,Sum.inr_injective⟩

omit [Fintype A] [Fintype E] [Fintype F] in
theorem orderedRightPins_iff (z : (A ⊕ P) → Bool) :
    fkPins ∅ (orderedRightPins A P) true z ↔ ∀ p, z (.inr p) = true := by
  constructor
  · intro hz p
    exact hz.2 _ (by simp [orderedRightPins])
  · intro hz
    refine ⟨by simp,?_⟩
    intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hx
    exact hz p

def orderedRightPinCollapse (A P : Type*) : A ⊕ P → A ⊕ Unit
  | .inl x => .inl x
  | .inr _ => .inr ()

def orderedPlusSpinEquiv (A P : Type*) :
    {z : (A ⊕ P) → Bool // ∀ p, z (.inr p) = true} ≃
    {z : (A ⊕ Unit) → Bool // ∀ p, z (.inr p) = true} where
  toFun z := ⟨Sum.elim (z.1 ∘ Sum.inl) (fun _ => true),fun _ => rfl⟩
  invFun z := ⟨Sum.elim (z.1 ∘ Sum.inl) (fun _ => true),fun _ => rfl⟩
  left_inv z := by
    apply Subtype.ext
    funext a
    cases a with
    | inl a => rfl
    | inr a => exact (z.2 a).symm
  right_inv z := by
    apply Subtype.ext
    funext a
    cases a with
    | inl a => rfl
    | inr a => exact (z.2 a).symm

omit [Fintype A] [Fintype P] [Fintype E] [Fintype F] in
theorem orderedPlusSpinEquiv_agree
    (z : {z : (A ⊕ P) → Bool // ∀ p, z (.inr p) = true}) (x : A ⊕ P) :
    (orderedPlusSpinEquiv A P z).val (orderedRightPinCollapse A P x) = z.val x := by
  cases x with
  | inl a => rfl
  | inr a => exact (z.2 a).symm

private theorem orderedPinned_sum_subtype {T : Type*} [Fintype T] (Q : T → Prop) (f : T → ℝ) :
    (∑ x : T, if Q x then f x else 0) = ∑ x : {x // Q x}, f x.1 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter Q) (fun x => by simp) f

private theorem orderedBondWeight_zero_of_zero_open (J : F → ℝ) (b : F → Bool) (e : F)
    (hJ : J e = 0) (hb : b e = true) : fkBondWeight J b = 0 := by
  unfold fkBondWeight
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  simp [hJ,hb]

omit [Fintype E] [Fintype F] in
theorem orderedRightPins_weight_sum {L : Type*} [Fintype L]
    (u v : L → A ⊕ P) (K : L → ℝ) (B : L → Bool) :
    fkPinnedBondWeight u v ∅ (orderedRightPins A P) K true B =
      ∑ z : {z : (A ⊕ P) → Bool // ∀ q, z (.inr q) = true}, fkJointWeight u v K B z.1 := by
  classical
  calc
    _ = ∑ z : (A ⊕ P) → Bool, @ite ℝ (∀ q, z (.inr q) = true)
        (Classical.propDecidable _) (fkJointWeight u v K B z) 0 := by
      unfold fkPinnedBondWeight
      apply Finset.sum_congr (by ext x; simp)
      intro z _
      by_cases hz : ∀ q, z (.inr q) = true
      · have h := (orderedRightPins_iff z).mpr hz
        rw [ite_eq_left h,ite_eq_left hz]
      · have h : ¬ fkPins ∅ (orderedRightPins A P) true z :=
          fun h => hz ((orderedRightPins_iff z).mp h)
        rw [ite_eq_right h,ite_eq_right hz]
    _ = _ := by
      refine (orderedPinned_sum_subtype (fun z : A ⊕ P → Bool => ∀ q, z (.inr q) = true)
        (fkJointWeight u v K B)).trans ?_
      apply Finset.sum_congr (by ext x; simp)
      intro z _
      rfl

/-- The factorization holds even with zero-strength discarded side
links crossing to a genuine dynamic spin: those links are closed on
support. Pin-only temporal links may have arbitrarily large weights. -/
theorem orderedHardPinCollapse_weight (s d : E ⊕ F → A ⊕ P)
    (J : E → ℝ) (B : F → ℝ)
    (hDrop : ∀ e : F, B e = 0 ∨ ∃ p q : P, s (.inr e) = .inr p ∧ d (.inr e) = .inr q)
    (a : E → Bool) (b : F → Bool) :
    fkPinnedBondWeight s d ∅ (orderedRightPins A P) (Sum.elim J B) true (Sum.elim a b) =
    fkPinnedBondWeight (orderedRightPinCollapse A P ∘ s ∘ Sum.inl)
      (orderedRightPinCollapse A P ∘ d ∘ Sum.inl) ∅ (orderedRightPins A Unit) J true a *
      fkBondWeight B b := by
  classical
  let s' := orderedRightPinCollapse A P ∘ s ∘ Sum.inl
  let d' := orderedRightPinCollapse A P ∘ d ∘ Sum.inl
  have hProd : fkBondWeight (Sum.elim J B) (Sum.elim a b) = fkBondWeight J a * fkBondWeight B b := by
    unfold fkBondWeight
    rw [Fintype.prod_sum_type]
    rfl
  have hJoint (z : {z : (A ⊕ P) → Bool // ∀ p, z (.inr p) = true}) :
      fkJointWeight s d (Sum.elim J B) (Sum.elim a b) z.1 =
        fkJointWeight s' d' J a (orderedPlusSpinEquiv A P z).val * fkBondWeight B b := by
    by_cases hW : fkBondWeight B b = 0
    · unfold fkJointWeight
      rw [hProd,hW]
      simp
    · have hComp : fkColorCompatible s d (Sum.elim a b) z.1 ↔
          fkColorCompatible s' d' a (orderedPlusSpinEquiv A P z).val := by
        constructor
        · intro h e he
          simpa only [s',d',Function.comp_apply,orderedPlusSpinEquiv_agree z] using h (.inl e) he
        · intro h f hf
          rcases f with e|e
          · simpa only [s',d',Function.comp_apply,orderedPlusSpinEquiv_agree z] using h e hf
          · rcases hDrop e with he|⟨p,q,h1,h2⟩
            · exact False.elim (hW (orderedBondWeight_zero_of_zero_open B b e he hf))
            · rw [h1,h2,z.2 p,z.2 q]
      unfold fkJointWeight
      rw [hComp,hProd]
      split_ifs <;> simp
  calc
    _ = ∑ z : {z : (A ⊕ P) → Bool // ∀ p, z (.inr p) = true},
        fkJointWeight s d (Sum.elim J B) (Sum.elim a b) z.1 :=
      orderedRightPins_weight_sum _ _ _ _
    _ = ∑ z : {z : (A ⊕ Unit) → Bool // ∀ p, z (.inr p) = true},
          fkJointWeight s' d' J a z.1 * fkBondWeight B b := by
      apply Fintype.sum_equiv (orderedPlusSpinEquiv A P)
      intro z
      exact hJoint z
    _ = _ := by
      rw [← Finset.sum_mul, orderedRightPins_weight_sum]
      apply congrArg (· * fkBondWeight B b)
      apply Finset.sum_congr (by ext x; simp)
      intro z _
      rfl

/-- A physical event that ignores the discarded bond labels has the
identical normalized conditional probability after pin collapse. -/
theorem orderedHardPinCollapse_event (s d : E ⊕ F → A ⊕ P) (J : E → ℝ) (B : F → ℝ)
    (hDrop : ∀ e : F, B e = 0 ∨ ∃ p q : P, s (.inr e) = .inr p ∧ d (.inr e) = .inr q)
    (D : (E → Bool) → Prop) :
    fkPinnedEventProbability s d ∅ (orderedRightPins A P) (Sum.elim J B)
        (fun w => D (w ∘ Sum.inl)) =
    fkPinnedEventProbability (orderedRightPinCollapse A P ∘ s ∘ Sum.inl)
      (orderedRightPinCollapse A P ∘ d ∘ Sum.inl) ∅ (orderedRightPins A Unit) J D := by
  classical
  letI : DecidableEq (E ⊕ F) := fun e f => Classical.propDecidable (e=f)
  let e := (Equiv.sumArrowEquivProdArrow E F Bool).symm
  let W := fkPinnedBondWeight (orderedRightPinCollapse A P ∘ s ∘ Sum.inl)
    (orderedRightPinCollapse A P ∘ d ∘ Sum.inl) ∅ (orderedRightPins A Unit) J true
  have htot : (∑ b : F → Bool, fkBondWeight B b) = 1 := by
    convert bernoulliProduct_totalMass (fun e => 1-Real.exp (-2*B e)) using 1
    apply Finset.sum_congr rfl
    intro b _
    unfold fkBondWeight bernoulliProductMass
    apply Finset.prod_congr rfl
    intro e _
    cases b e <;> simp [bernoulliBitMass]
  have hS (P' : (E → Bool) → Prop) :
      (∑ w : E ⊕ F → Bool, if P' (w ∘ Sum.inl) then
        fkPinnedBondWeight s d ∅ (orderedRightPins A P) (Sum.elim J B) true w else 0) =
       ∑ a : E → Bool, if P' a then W a else 0 := by
    calc
      _ = ∑ z : (E → Bool) × (F → Bool), (if P' z.1 then W z.1 else 0)*fkBondWeight B z.2 := by
        symm
        apply Fintype.sum_equiv e
        intro z
        change (if P' z.1 then W z.1 else 0)*fkBondWeight B z.2 =
          if P' z.1 then fkPinnedBondWeight s d ∅ (orderedRightPins A P) (Sum.elim J B)
            true (Sum.elim z.1 z.2) else 0
        rw [orderedHardPinCollapse_weight s d J B hDrop]
        split_ifs <;> simp [W]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        change (∑ b, (if P' a then W a else 0)*fkBondWeight B b) = _
        rw [← Finset.mul_sum,htot,mul_one]
  have hp := hS D
  have hq := hS (fun _ => True)
  simp only [ite_true] at hq
  unfold fkPinnedEventProbability
  exact congrArg₂ (· / ·) hp hq
end TFIMCKG
