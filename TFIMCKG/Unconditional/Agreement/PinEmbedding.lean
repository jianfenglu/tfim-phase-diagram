module
public import TFIMCKG.Unconditional.Agreement.PinCost

/-! Restriction of an all-plus conditioned FK graph. The unrepresented
vertices must be pinned, and each unrepresented bond must have both ends
pinned. Such bonds retain independent Bernoulli weights. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

namespace Agreement

private theorem raw_sum (s d : E → V) (J : E → ℝ) (P : Set V) (a : E → Bool) :
    orderedFKPinSetRaw s d J P a =
      ∑ z : {z : V → Bool // ∀ x ∈ P, z x = true}, fkJointWeight s d J a z.val := by
  rw [orderedFKPinSetRaw_eq_pinned, fkPinnedBondWeight]
  have hp (z : V → Bool) :
      fkPins (Finset.univ.filter (· ∈ P)) ∅ true z ↔ ∀ x ∈ P, z x = true := by
    simp [fkPins]
  simp_rw [hp]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by simp) _

omit [Fintype V] [Fintype W] in
private def restrictColors (ev : V ↪ W) (P : Set V) (Q : Set W)
    (hp : ∀ x, ev x ∈ Q ↔ x ∈ P) (hv : ∀ y, (¬ ∃ x, ev x = y) → y ∈ Q) :
    {z : W → Bool // ∀ y ∈ Q, z y = true} ≃ {z : V → Bool // ∀ x ∈ P, z x = true} where
  toFun z := ⟨z.val ∘ ev, fun x hx => z.property _ ((hp x).mpr hx)⟩
  invFun z := ⟨Function.extend ev z.val (fun _ => true), by
    intro y hy
    by_cases h : ∃ x, ev x = y
    · obtain ⟨x,rfl⟩ := h
      rw [ev.injective.extend_apply]
      exact z.property x ((hp x).mp hy)
    · exact Function.extend_apply' _ _ _ h⟩
  left_inv z := by
    apply Subtype.ext
    funext y
    change Function.extend ev (z.val ∘ ev) (fun _ => true) y = z.val y
    by_cases h : ∃ x, ev x = y
    · obtain ⟨x,rfl⟩ := h
      exact ev.injective.extend_apply _ _ x
    · rw [Function.extend_apply' _ _ _ h]
      exact (z.property y (hv y h)).symm
  right_inv z := Subtype.ext (funext fun x => ev.injective.extend_apply z.val (fun _ => true) x)

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] in
private theorem compat_restrict (ev : V ↪ W) (ee : E ↪ F)
    (s d : E → V) (S D : F → W) (Q : Set W)
    (hi : ∀ e, (ev (s e) = S (ee e) ∧ ev (d e) = D (ee e)) ∨
      (ev (s e) = D (ee e) ∧ ev (d e) = S (ee e)))
    (he : ∀ j, (¬ ∃ i, ee i = j) → S j ∈ Q ∧ D j ∈ Q)
    (a : F → Bool) (z : W → Bool) (hz : ∀ y ∈ Q, z y = true) :
    fkColorCompatible S D a z ↔ fkColorCompatible s d (a ∘ ee) (z ∘ ev) := by
  constructor
  · intro h i h₀
    have h₁ := h (ee i) h₀
    rcases hi i with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact (congrArg z hs).trans (h₁.trans (congrArg z hd.symm))
    · exact (congrArg z hs).trans (h₁.symm.trans (congrArg z hd.symm))
  · intro h j h₀
    by_cases hmem : ∃ i, ee i = j
    · obtain ⟨i,rfl⟩ := hmem
      have h₁ : z (ev (s i)) = z (ev (d i)) := h i h₀
      rcases hi i with ⟨hs,hd⟩|⟨hs,hd⟩
      · rwa [← hs, ← hd]
      · rwa [← hd, ← hs, eq_comm]
    · exact (hz _ (he j hmem).1).trans (hz _ (he j hmem).2).symm

/-- Raw weights agree after separating the Bernoulli product on discarded labels. -/
private theorem raw_split (ev : V ↪ W) (ee : E ↪ F)
    (s d : E → V) (S D : F → W) (P : Set V) (Q : Set W) (J : E → ℝ) (K : F → ℝ)
    (hi : ∀ e, (ev (s e) = S (ee e) ∧ ev (d e) = D (ee e)) ∨
      (ev (s e) = D (ee e) ∧ ev (d e) = S (ee e)))
    (hp : ∀ x, ev x ∈ Q ↔ x ∈ P) (hv : ∀ y, (¬ ∃ x, ev x = y) → y ∈ Q)
    (he : ∀ j, (¬ ∃ i, ee i = j) → S j ∈ Q ∧ D j ∈ Q)
    (hJ : ∀ i, J i = K (ee i)) (a : F → Bool) :
    orderedFKPinSetRaw S D K Q a = orderedFKPinSetRaw s d J P (a ∘ ee) *
      fkBondWeight (fun i : {j : F // ¬ ∃ k, ee k = j} => K i.val) (a ∘ Subtype.val) := by
  let B := {j : F // ¬ ∃ k, ee k = j}
  have hprod : fkBondWeight K a = fkBondWeight J (a ∘ ee) *
      fkBondWeight (fun i : B => K i.val) (a ∘ Subtype.val) := by
    unfold fkBondWeight
    rw [← Equiv.prod_comp (embeddingComplementEquiv ee), Fintype.prod_sum_type]
    simp_rw [hJ]
    rfl
  rw [raw_sum, raw_sum, Finset.sum_mul]
  apply Fintype.sum_equiv (restrictColors ev P Q hp hv)
  intro z
  change fkJointWeight S D K a z.val =
    fkJointWeight s d J (a ∘ ee) (z.val ∘ ev) * _
  rw [fkJointWeight, fkJointWeight, compat_restrict ev ee s d S D Q hi he a z.val z.property,
    hprod, ite_mul, zero_mul]

private theorem factor_sum (ee : E ↪ F) (K : F → ℝ) (f : (E → Bool) → ℝ) :
    (∑ a : F → Bool, f (a ∘ ee) *
      fkBondWeight (fun i : {j : F // ¬ ∃ k, ee k = j} => K i.val) (a ∘ Subtype.val)) =
    ∑ b, f b := by
  let B := {j : F // ¬ ∃ k, ee k = j}
  let H : B → ℝ := fun i => K i.val
  let e := (Equiv.arrowCongr (embeddingComplementEquiv ee).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow E B Bool)
  have htot : (∑ c : B → Bool, fkBondWeight H c) = 1 := by
    refine Eq.trans ?_ (bernoulliProduct_totalMass (fun i => 1 - Real.exp (-2 * H i)))
    apply Finset.sum_congr (by ext; simp)
    intro c _
    apply Finset.prod_congr rfl
    intro i _
    cases c i <;> simp [bernoulliBitMass]
  calc
    _ = ∑ p : (E → Bool) × (B → Bool), f p.1 * fkBondWeight H p.2 := by
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, htot, mul_one]

end Agreement

open Agreement in
theorem orderedFKPinSetMean_restrict (ev : V ↪ W) (ee : E ↪ F)
    (s d : E → V) (S D : F → W) (P : Set V) (Q : Set W) (J : E → ℝ) (K : F → ℝ)
    (hi : ∀ e, (ev (s e) = S (ee e) ∧ ev (d e) = D (ee e)) ∨
      (ev (s e) = D (ee e) ∧ ev (d e) = S (ee e)))
    (hp : ∀ x, ev x ∈ Q ↔ x ∈ P) (hv : ∀ y, (¬ ∃ x, ev x = y) → y ∈ Q)
    (he : ∀ j, (¬ ∃ i, ee i = j) → S j ∈ Q ∧ D j ∈ Q)
    (hJ : ∀ i, J i = K (ee i)) (f : (E → Bool) → ℝ) :
    orderedFKPinSetMean S D K Q (fun a => f (a ∘ ee)) = orderedFKPinSetMean s d J P f := by
  unfold orderedFKPinSetMean
  simp_rw [raw_split ev ee s d S D P Q J K hi hp hv he hJ]
  apply congrArg₂ (· / ·)
  · simp_rw [mul_right_comm _ (fkBondWeight _ _) (f _)]
    exact factor_sum ee K (fun a => orderedFKPinSetRaw s d J P a * f a)
  · exact factor_sum ee K _

end TFIMCKG
