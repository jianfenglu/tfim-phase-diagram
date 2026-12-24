module
public import TFIMCKG.OrderedFKIntrinsicEmbedding
public import TFIMCKG.FKInducedDomain
public import TFIMCKG.CriticalSquareEmbedding

/-! Exact domain monotonicity for arbitrary decreasing observables
supported on an embedded physical bond graph, not just pair events. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

section Reindex
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

theorem orderedFKAverage_iso (ev : V ≃ W) (ee : E ≃ F)
    (s d : E → V) (s' d' : F → W) (J : E → ℝ) (K : F → ℝ)
    (hE : orderedIncidenceIso ev ee s d s' d') (hJ : ∀ e, J e = K (ee e))
    (A : (E → Bool) → ℝ) (B : (F → Bool) → ℝ) (hA : ∀ ω, A (ω ∘ ee) = B ω) :
    fkFreeAverage s d J A = fkFreeAverage s' d' K B := by
  classical
  let f := Equiv.arrowCongr ee (Equiv.refl Bool)
  have hf (a : E → Bool) : a = f a ∘ ee := by funext x; simp [f]
  have hw (a : E → Bool) := orderedFKBondMarginal_iso hE J K hJ a (f a) (congrFun (hf a))
  have hobs (a : E → Bool) : A a = B (f a) :=
    (congrArg A (hf a)).trans (hA (f a))
  unfold fkFreeAverage fkFreePartition
  apply congrArg₂ (· / ·)
  · apply Fintype.sum_equiv f
    intro a
    rw [hobs,hw]
  · exact Fintype.sum_equiv f _ _ hw

end Reindex

section Extension
variable {V U E G : Type*} [Fintype V] [Fintype U] [Fintype E] [Fintype G]

theorem orderedFKFreeAverage_zero_extension (s d : E → V) (J : E → ℝ)
    (p q : G → V ⊕ U) (A : (E → Bool) → ℝ) :
    fkFreeAverage (Sum.elim (Sum.inl ∘ s) p) (Sum.elim (Sum.inl ∘ d) q)
      (Sum.elim J (fun _ => 0)) (fun ω => A (ω ∘ Sum.inl)) =
    fkFreeAverage s d J A := by
  classical
  letI : DecidableEq (V ⊕ U) := Classical.decEq _
  letI : DecidableEq (E ⊕ G) := Classical.decEq _
  let S := Sum.elim (Sum.inl ∘ s) p
  let D := Sum.elim (Sum.inl ∘ d) q
  let B := Sum.elim J (fun _ : G => (0:ℝ))
  let f := (Equiv.sumArrowEquivProdArrow E G Bool).symm
  let g := (Equiv.sumArrowEquivProdArrow V U Bool).symm
  let c : ℝ := Fintype.card (U → Bool)
  have hJoint (a : E → Bool) (b : G → Bool) (u : V → Bool) (v : U → Bool) :
      fkJointWeight S D B (Sum.elim a b) (Sum.elim u v) =
        if b = (fun _ => false) then fkJointWeight s d J a u else 0 := by
    have hw : fkBondWeight B (Sum.elim a b) = fkBondWeight J a * fkBondWeight (fun _ : G => 0) b := by
      unfold fkBondWeight
      rw [Fintype.prod_sum_type]
      rfl
    by_cases hb : b = (fun _ => false)
    · subst b
      have hc : fkColorCompatible S D (Sum.elim a (fun _ => false)) (Sum.elim u v) ↔
          fkColorCompatible s d a u := by
        constructor
        · intro h e he
          exact h (.inl e) he
        · intro h e he
          rcases e with e|e
          · exact h e he
          · cases he
      unfold fkJointWeight
      rw [hw,hc]
      simp [fkBondWeight]
    · have hn : ∃ j, b j = true := by
        by_contra hn
        apply hb
        funext j
        exact Bool.eq_false_of_ne_true (fun h => hn ⟨j,h⟩)
      obtain ⟨j,hj⟩ := hn
      have h₀ : fkBondWeight (fun _ : G => 0) b = 0 := by
        unfold fkBondWeight
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [hj]
      unfold fkJointWeight
      simp [hb,hw,h₀]
  have hW (a : E → Bool) (b : G → Bool) :
      fkFreeBondMarginal S D B (Sum.elim a b) =
        if b = (fun _ => false) then c * fkFreeBondMarginal s d J a else 0 := by
    unfold fkFreeBondMarginal
    calc
      _ = ∑ z : (V → Bool) × (U → Bool),
        if b = (fun _ => false) then fkJointWeight s d J a z.1 else 0 := by
        symm
        apply Fintype.sum_equiv g
        intro z
        exact (hJoint a b z.1 z.2).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        by_cases hb : b = (fun _ => false)
        · simp only [hb,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,c,Finset.mul_sum]
        · simp [hb]
  have hS (F : (E → Bool) → ℝ) :
      (∑ ω : E ⊕ G → Bool, F (ω ∘ Sum.inl) * fkFreeBondMarginal S D B ω) =
        c*∑ a, F a * fkFreeBondMarginal s d J a := by
    calc
      _ = ∑ z : (E → Bool) × (G → Bool),
          if z.2 = (fun _ => false) then c*(F z.1 * fkFreeBondMarginal s d J z.1) else 0 := by
        symm
        apply Fintype.sum_equiv f
        intro z
        change _ = F z.1 * fkFreeBondMarginal S D B (Sum.elim z.1 z.2)
        rw [hW]
        split_ifs <;> ring
      _ = _ := by
        rw [Fintype.sum_prod_type,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_ite_eq']
        simp
  let n := ∑ a, A a * fkFreeBondMarginal s d J a
  let z := ∑ a, fkFreeBondMarginal s d J a
  have hn := hS A
  have hz := hS (fun _ => 1)
  simp only [one_mul] at hz
  have hc : c ≠ 0 := by
    change ((Fintype.card (U → Bool) : ℕ) : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (U → Bool)).ne' 
  unfold fkFreeAverage fkFreePartition
  calc
    _ = (c*n)/(c*z) := by
      apply congrArg₂ (· / ·)
      · simpa only [mul_comm] using hn
      · exact hz
    _ = _ := by
      rw [mul_div_mul_left _ _ hc]
      apply congrArg (· / z)
      unfold n
      apply Finset.sum_congr (by ext a; simp)
      intro a _
      exact mul_comm _ _

theorem orderedFKAverage_extend_decreasing (s d : E → V) (J : E → ℝ)
    (p q : G → V ⊕ U) (B : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hB : ∀ e, 0 ≤ B e) (A : (E → Bool) → ℝ) (hA : Antitone A) (hbound : ∀ a, A a ≤ 1) :
    fkFreeAverage (Sum.elim (Sum.inl ∘ s) p) (Sum.elim (Sum.inl ∘ d) q)
      (Sum.elim J B) (fun ω => A (ω ∘ Sum.inl)) ≤ fkFreeAverage s d J A := by
  let S := Sum.elim (Sum.inl ∘ s) p
  let D := Sum.elim (Sum.inl ∘ d) q
  let J₀ := Sum.elim J (fun _ : G => (0:ℝ))
  let J₁ := Sum.elim J B
  have hJ₀ (e : E ⊕ G) : 0 ≤ J₀ e := by
    cases e with
    | inl e => exact hJ e
    | inr e => exact le_rfl
  have hJ₁ (e : E ⊕ G) : J₀ e ≤ J₁ e := by
    cases e with
    | inl e => exact le_rfl
    | inr e => exact hB e
  have hJ₁' (e : E ⊕ G) : 0 ≤ J₁ e := (hJ₀ e).trans (hJ₁ e)
  have hmono : Monotone (fun ω : E ⊕ G → Bool => 1 - A (ω ∘ Sum.inl)) := by
    intro a b h
    exact sub_le_sub_left (hA (show a ∘ Sum.inl ≤ b ∘ Sum.inl from fun e => h (.inl e))) 1
  have hm := fkFreeAverage_coupling_mono S D J₀ J₁ hJ₀ hJ₁ (fun ω => 1 - A (ω ∘ Sum.inl))
    (fun a => sub_nonneg.mpr (hbound _)) hmono
  have hneg (J : E ⊕ G → ℝ) (hJ : ∀ e, 0 ≤ J e) :
      fkFreeAverage S D J (fun ω => 1 - A (ω ∘ Sum.inl)) =
        1 - fkFreeAverage S D J (fun ω => A (ω ∘ Sum.inl)) := by
    unfold fkFreeAverage
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,sub_div]
    congr 1
    exact div_self (fkFreePartition_pos S D J hJ).ne'
  rw [hneg J₀ hJ₀,hneg J₁ hJ₁'] at hm
  rw [← orderedFKFreeAverage_zero_extension s d J p q A]
  linarith only [hm]

end Extension
section Embedding
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

/-- Embedding a physical event into a larger graph lowers its
probability when the event is decreasing and the matching old edge
strengths are unchanged. All new vertex and edge labels are literal. -/
theorem orderedFKAverage_injective_decreasing (ev : V ↪ W) (ee : E ↪ F)
    (s d : E → V) (s' d' : F → W) (J : E → ℝ) (K : F → ℝ)
    (hE : ∀ e, (ev (s e) = s' (ee e) ∧ ev (d e) = d' (ee e)) ∨
      (ev (s e) = d' (ee e) ∧ ev (d e) = s' (ee e)))
    (hJ : ∀ e, J e = K (ee e)) (hK : ∀ e, 0 ≤ K e)
    (A : (E → Bool) → ℝ) (hA : Antitone A) (hAB : ∀ a, A a ≤ 1) :
    fkFreeAverage s' d' K (fun ω => A (ω ∘ ee)) ≤ fkFreeAverage s d J A := by
  let V₁ := {w : W // ¬ ∃ a, ev a = w}
  let E₁ := {e : F // ¬ ∃ b, ee b = e}
  letI : Fintype V₁ := inferInstanceAs (Fintype {w : W // ¬ ∃ a, ev a = w})
  letI : Fintype E₁ := inferInstanceAs (Fintype {e : F // ¬ ∃ b, ee b = e})
  let ev' := embeddingComplementEquiv ev
  let ee' := embeddingComplementEquiv ee
  let S (g : E₁) : V ⊕ V₁ := ev'.symm (s' g.val)
  let D (g : E₁) : V ⊕ V₁ := ev'.symm (d' g.val)
  let B (g : E₁) := K g.val
  have hs : orderedIncidenceIso ev' ee' (Sum.elim (Sum.inl ∘ s) S)
      (Sum.elim (Sum.inl ∘ d) D) s' d' := by
    intro e
    rcases e with e|e
    · exact hE e
    · exact .inl ⟨ev'.apply_symm_apply _, ev'.apply_symm_apply _⟩
  have hj (e : E ⊕ E₁) : Sum.elim J B e = K (ee' e) := by
    rcases e with e|e
    · exact hJ e
    · rfl
  have h := orderedFKAverage_extend_decreasing s d J S D B
    (fun e => (hJ e).symm ▸ hK (ee e)) (fun e => hK e.val) A hA hAB
  rw [orderedFKAverage_iso ev' ee' _ _ _ _ _ _ hs hj _ _ (fun _ => rfl)] at h
  exact h

end Embedding
end TFIMCKG
