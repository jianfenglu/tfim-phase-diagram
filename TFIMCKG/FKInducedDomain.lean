module
public import TFIMCKG.CriticalQuantumShell
public import TFIMCKG.FKCouplingMonotonicity

/-! Exact free domain monotonicity, including arbitrary added vertices. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V U E G : Type*} [Fintype V] [Fintype U] [Fintype E] [Fintype G]

theorem fkConnectionProb_isolatedExtension (s d : E → V) (J : E → ℝ)
    (p q : G → V ⊕ U) (x y : V) :
    fkConnectionProb s d J x y =
      fkConnectionProb (Sum.elim (Sum.inl ∘ s) p) (Sum.elim (Sum.inl ∘ d) q)
        (Sum.elim J (fun _ => 0)) (.inl x) (.inl y) := by
  classical
  let src := Sum.elim (Sum.inl ∘ s) p
  let dst := Sum.elim (Sum.inl ∘ d) q
  let W := Sum.elim J (fun _ : G => (0:ℝ))
  let e : (V → Bool) × (U → Bool) ≃ ((V ⊕ U) → Bool) :=
    ⟨fun a => Sum.elim a.1 a.2, fun a => (a ∘ Sum.inl,a ∘ Sum.inr),
      (by intro a; apply Prod.ext <;> funext x <;> rfl),
      (by intro a; funext v; cases v <;> rfl)⟩
  have hw (a : V → Bool) (b : U → Bool) :
      fkSpinWeight src dst W (Sum.elim a b) = fkSpinWeight s d J a := by
    unfold fkSpinWeight
    rw [Fintype.prod_sum_type]
    simp [src,dst,W]
  have hh (F : (V → Bool) → ℝ) :
      (∑ a : (V ⊕ U) → Bool, F (a ∘ Sum.inl) * fkSpinWeight src dst W a) =
      (Fintype.card (U → Bool) : ℝ) * ∑ a, F a * fkSpinWeight s d J a := by
    calc
      _ = ∑ a : (V → Bool) × (U → Bool), F a.1 * fkSpinWeight s d J a.1 := by
        symm
        refine Fintype.sum_equiv e _ _ fun a => ?_
        change _ = F ((Sum.elim a.1 a.2) ∘ Sum.inl) * fkSpinWeight src dst W (Sum.elim a.1 a.2)
        rw [hw]
        rfl
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by simp [nsmul_eq_mul]
  let F (a : V → Bool) := spin (a x) * spin (a y)
  have hN := hh F
  have hD := hh (fun _ => 1)
  simp only [one_mul] at hD
  have c₁ := fkFreeSpin_twoPoint_eq_connection s d J x y
  have c₂ := fkFreeSpin_twoPoint_eq_connection src dst W (.inl x) (.inl y)
  refine c₁.symm.trans ((?_ : _ = _) |>.trans c₂)
  have hn := congrArg₂ (· / ·) hN hD
  have hcard : (Fintype.card (U → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (U → Bool)).ne'
  rw [mul_div_mul_left _ _ hcard] at hn
  convert hn.symm using 2 <;>
    apply Finset.sum_congr (by ext z; simp) <;> intro z _ <;> rfl

theorem fkConnectionProb_extend (s d : E → V) (J : E → ℝ)
    (p q : G → V ⊕ U) (B : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hB : ∀ e, 0 ≤ B e) (x y : V) :
    fkConnectionProb s d J x y ≤
      fkConnectionProb (Sum.elim (Sum.inl ∘ s) p) (Sum.elim (Sum.inl ∘ d) q)
        (Sum.elim J B) (.inl x) (.inl y) := by
  have hz : ∀ e : E ⊕ G, 0 ≤ Sum.elim J (fun _ => (0:ℝ)) e := by
    rintro (e|e)
    · exact hJ e
    · exact le_rfl
  have hh : ∀ e : E ⊕ G, Sum.elim J (fun _ => (0:ℝ)) e ≤ Sum.elim J B e := by
    rintro (e|e)
    · exact le_rfl
    · exact hB e
  rw [fkConnectionProb_isolatedExtension s d J p q x y]
  apply fkFreeAverage_coupling_mono _ _ _ _ hz hh
  · intro a
    split <;> norm_num
  · intro a b hab
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact (hb (fkIntrinsicConnected_mono hab ha)).elim
    · norm_num
    · exact le_rfl

end TFIMCKG
