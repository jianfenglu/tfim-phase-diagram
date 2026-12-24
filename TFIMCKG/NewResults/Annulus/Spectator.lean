module

public import TFIMCKG.NewResults.Tile.Embed

/-!
# Discarding independent spectator spins from a twist ratio

Outside a free tile our square indexing can retain disjoint time
circles. These have no twisted bonds. Swap the spectator spins of
two replicas to cancel their contribution, then drop every edge
whose remaining coefficient is zero. See Appendix J.6.1–2.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ) (p : E → Bool)

private def keepSpin (R : V → Prop) (x y : SpinConfig V) : SpinConfig V :=
  fun v => if R v then x v else y v

private theorem swap_spectators (R : V → Prop) (A : E → Prop)
    (h : ∀ e, J e ≠ 0 → if A e then R (s e) ∧ R (d e)
      else ¬ R (s e) ∧ ¬ R (d e) ∧ p e = false) (x y : SpinConfig V) :
    let K e := if A e then J e else 0
    fkSpinWeight s d (sheetSign p * J) x * fkSpinWeight s d K y =
      fkSpinWeight s d (sheetSign p * K) (keepSpin R x y) *
        fkSpinWeight s d J (keepSpin R y x) := by
  intro K
  unfold fkSpinWeight
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases he : J e = 0
  · simp [K,he]
  have hs := h e he
  by_cases ha : A e
  · rw [ite_eq_left ha] at hs
    simp [K,ha,keepSpin,hs.1,hs.2]
  rw [ite_eq_right ha] at hs
  simp [K,ha,keepSpin,hs.1,hs.2.1,sheetSign,hs.2.2,spin]

variable [Fintype V] [DecidableEq V]

theorem signedRatio_ignore_spectators (R : V → Prop) (A : E → Prop)
    (h : ∀ e, J e ≠ 0 → if A e then R (s e) ∧ R (d e)
      else ¬ R (s e) ∧ ¬ R (d e) ∧ p e = false) :
    signedRatio s d J p = signedRatio s d (fun e => if A e then J e else 0) p := by
  have hZ (P : E → ℝ) :
      Real.exp (fieldLogZ s d P 0) = ∑ x, fkSpinWeight s d P x := by
    rw [fieldLogZ,Real.exp_log (disorderedSpinNormalized_den_pos _
      (disorderedIsingWeight_pos _ _ _ _))]
    simp only [disorderedIsingWeight,Pi.zero_apply,zero_mul,sum_const_zero,Real.exp_zero,mul_one]
  let T (z : SpinConfig V × SpinConfig V) :=
    (keepSpin R z.1 z.2,keepSpin R z.2 z.1)
  have ht : Function.Involutive T := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext v <;> by_cases hv : R v <;> simp [T,keepSpin,hv]
  unfold signedRatio
  rw [Real.exp_sub,Real.exp_sub,div_eq_div_iff (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    hZ,hZ,hZ,hZ,sum_mul_sum,sum_mul_sum,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (ht.toPerm _) _ _ fun z => swap_spectators s d J p R A h z.1 z.2

theorem fieldLogZ_restrict_edges (A : E → Prop) [DecidablePred A] :
    fieldLogZ s d (fun e => if A e then J e else 0) 0 =
    fieldLogZ (s ∘ (Subtype.val : Subtype A → E)) (d ∘ Subtype.val) (J ∘ Subtype.val) 0 := by
  unfold fieldLogZ
  refine congrArg _ (sum_congr rfl fun x _ => ?_)
  simp only [disorderedIsingWeight,Pi.zero_apply,zero_mul,sum_const_zero,Real.exp_zero,mul_one]
  unfold fkSpinWeight
  simp only [Function.comp_apply]
  rw [← prod_subtype (univ.filter A) (by simp : ∀ e, e ∈ univ.filter A ↔ A e)
    (fun e => Real.exp (J e * spin (x (s e)) * spin (x (d e))))]
  simp only [prod_filter,ite_mul,zero_mul,apply_ite Real.exp,Real.exp_zero]

theorem signedRatio_restrict_edges (A : E → Prop) [DecidablePred A] :
    signedRatio s d (fun e => if A e then J e else 0) p =
      signedRatio (s ∘ (Subtype.val : Subtype A → E)) (d ∘ Subtype.val)
        (J ∘ Subtype.val) (p ∘ Subtype.val) := by
  have he : sheetSign p * (fun e => if A e then J e else 0) =
      (fun e => if A e then (sheetSign p * J) e else 0) := by
    funext e
    simp [mul_ite]
  rw [signedRatio,signedRatio,he,fieldLogZ_restrict_edges,fieldLogZ_restrict_edges]
  rfl

end TFIMCKG
