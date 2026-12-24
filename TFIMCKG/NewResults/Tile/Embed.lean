module

public import TFIMCKG.NewResults.AspectFree.Parity
public import TFIMCKG.NewResults.Mask.Signed

/-!
# Comparison with an embedded signed subgraph

Appendix J.6.2, L5186. Sum out spectator spins, then increase the
couplings on the common vertex set. This compares the two twist
ratios. No event monotonicity for the parity graph is assumed.
-/

public noncomputable section
namespace TFIMCKG
open Finset Function
open scoped Classical

variable {V W E F : Type}

theorem spin_sum_embedding [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (G : SpinConfig V → ℝ) :
    Fintype.card (SpinConfig V) * (∑ x : SpinConfig W, G (x ∘ f)) =
      Fintype.card (SpinConfig W) * ∑ y, G y := by
  have hs {U : Type} [Fintype U] [DecidableEq U] (H : SpinConfig U → ℝ) (z : SpinConfig U) :
      (∑ x, H (exteriorSpinXor z x)) = ∑ x, H x := by
    have hi : Involutive (exteriorSpinXor z) := fun x => by funext u; simp [exteriorSpinXor]
    exact Equiv.sum_comp (hi.toPerm _) H
  let A (y : SpinConfig V) (x : SpinConfig W) := G (exteriorSpinXor (x ∘ f) y)
  have he (y : SpinConfig V) :
      (∑ x, A y x) = ∑ x : SpinConfig W, G (x ∘ f) := by
    refine Eq.trans ?_ (hs (fun x => G (x ∘ f)) (extend f y (fun _ => false)))
    refine sum_congr rfl fun x _ => congrArg G (funext fun v => ?_)
    simp [exteriorSpinXor,f.injective.extend_apply,Bool.xor_comm]
  have hz (y : SpinConfig W) : (∑ x, A x y) = ∑ x, G x := hs G _
  have h := sum_comm (f := A) (s := univ) (t := univ)
  simpa only [he,hz,sum_const,card_univ,nsmul_eq_mul] using h

variable [Fintype E] [Fintype F] (s d : E → V) (s' d' : F → W)
  (f : V ↪ W) (e : E ↪ F) {J : E → ℝ}

theorem fkSpinWeight_extend (he : ∀ i, J i ≠ 0 →
    (s' (e i) = f (s i) ∧ d' (e i) = f (d i)) ∨
    (s' (e i) = f (d i) ∧ d' (e i) = f (s i))) (x : SpinConfig W) :
    fkSpinWeight s' d' (extend e J 0) x = fkSpinWeight s d J (x ∘ f) := by
  unfold fkSpinWeight
  refine Eq.trans ?_ (prod_extend_one_of_injective _ e.injective fun _ => mem_univ _)
  refine prod_congr rfl fun j _ => ?_
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    rw [e.injective.extend_apply,e.injective.extend_apply]
    by_cases hi : J i = 0
    · simp [hi]
    rcases he i hi with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [ha,hb]; rfl
    rw [ha,hb,mul_right_comm]; rfl
  simp only [extend_apply' _ _ _ h, Pi.zero_apply,zero_mul,Real.exp_zero,Pi.one_apply]

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem exp_fieldLogZ_extend (he : ∀ i, J i ≠ 0 →
    (s' (e i) = f (s i) ∧ d' (e i) = f (d i)) ∨
    (s' (e i) = f (d i) ∧ d' (e i) = f (s i))) :
    Fintype.card (SpinConfig V) * Real.exp (fieldLogZ s' d' (extend e J 0) 0) =
      Fintype.card (SpinConfig W) * Real.exp (fieldLogZ s d J 0) := by
  rw [fieldLogZ,fieldLogZ,Real.exp_log (disorderedSpinNormalized_den_pos _
    (disorderedIsingWeight_pos _ _ _ _)),Real.exp_log (disorderedSpinNormalized_den_pos _
    (disorderedIsingWeight_pos _ _ _ _))]
  simp only [disorderedIsingWeight,Pi.zero_apply,zero_mul,sum_const_zero,Real.exp_zero,mul_one,
    fkSpinWeight_extend s d s' d' f e he]
  exact spin_sum_embedding f (fkSpinWeight s d J)

theorem signedRatio_embedding_le {K : F → ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hJK : ∀ i, J i ≤ K (e i)) (p : E → Bool) (q : F → Bool)
    (he : ∀ i, J i ≠ 0 → p i = q (e i) ∧
      ((s' (e i) = f (s i) ∧ d' (e i) = f (d i)) ∨
       (s' (e i) = f (d i) ∧ d' (e i) = f (s i)))) :
    signedRatio s' d' K q ≤ signedRatio s d J p := by
  have hz : 0 ≤ extend e J 0 ∧ extend e J 0 ≤ K := by
    constructor <;> intro j <;> by_cases hj : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact hJ i
    · rw [extend_apply' _ _ _ hj]
    · obtain ⟨i,rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact hJK i
    rw [extend_apply' _ _ _ hj]
    exact hK j
  have hq : sheetSign q * extend e J 0 = extend e (sheetSign p * J) 0 := by
    funext j
    rw [Pi.mul_apply]
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [e.injective.extend_apply,e.injective.extend_apply,Pi.mul_apply]
      by_cases hi : J i = 0
      · simp [hi]
      rw [sheetSign,sheetSign,(he i hi).1]
    simp only [extend_apply' _ _ _ hj,Pi.zero_apply,mul_zero]
  unfold signedRatio
  refine (Real.exp_le_exp.mpr (fieldLogZ_signed_ratio_antitone s' d' hz.1 hz.2
    (fun i => (abs_sheetSign q i).le))).trans_eq ?_
  have hv : 0 < (Fintype.card (SpinConfig V):ℝ) := by positivity
  have hw : 0 < (Fintype.card (SpinConfig W):ℝ) := by positivity
  rw [hq,Real.exp_sub,Real.exp_sub,← mul_div_mul_left _ _ hv.ne',
    exp_fieldLogZ_extend s d s' d' f e (J := sheetSign p * J)
      (fun i h => (he i (right_ne_zero_of_mul h)).2),
    exp_fieldLogZ_extend s d s' d' f e (J := J) (fun i h => (he i h).2),
    mul_div_mul_left _ _ hw.ne']

end TFIMCKG
