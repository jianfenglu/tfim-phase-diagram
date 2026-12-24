module

public import TFIMCKG.NewResults.Seams.Toggle

/-!
# Pooled switching with different deleted bonds

Appendix J.5, L5157–5159. Start from the equal-coupling pair law and
record deletion by zero parities on the relevant edge sets. The
switch does not need the reserve on either seam. Factors from the
missing even-count series will cancel in the normalized ratio.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

theorem cycleMass_zero_on (A : Set E) [DecidablePred (fun e => e ∈ A)] (P : E → Bool) :
    cycleMass s d (fun e => if e ∈ A then 0 else J e) P =
      if ∀ e ∈ A, P e = false then cycleMass s d J P else 0 := by
  by_cases ha : ∀ e ∈ A, P e = false
  · rw [ite_eq_left ha,cycleMass_eq,cycleMass_eq]
    split
    · refine prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ A
      · simp only [ha e he,Bool.false_eq_true,↓reduceIte]
      rw [ite_eq_right he]
    rfl
  rw [ite_eq_right ha,cycleMass_eq]
  split
  · push Not at ha
    obtain ⟨e,he,hp⟩ := ha
    exact prod_eq_zero (mem_univ e) (by simp [he,Bool.eq_true_of_not_eq_false hp])
  rfl

theorem SeamMovable.congr {A B : Set E} {Q R U U' : E → Bool}
    (hb : ∀ e ∈ B, Q e = R e) (hu : ∀ e ∉ A ∪ B, U e = U' e)
    (h₁ : Q ≤ U) (h₂ : R ≤ U') :
    SeamMovable s d A B Q U ↔ SeamMovable s d A B R U' := by
  unfold SeamMovable
  refine exists_congr fun T => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨ht,ha,htb⟩
    refine ⟨fun e => ?_,ha,fun e he => (htb e he).trans (hb e he)⟩
    by_cases he : e ∈ A ∪ B
    · rcases he with he | he
      · simp [ha e he]
      rw [htb e he,hb e he]
      exact h₂ e
    rw [← hu e he]
    exact ht e
  · rintro ⟨ht,ha,htb⟩
    refine ⟨fun e => ?_,ha,fun e he => (htb e he).trans (hb e he).symm⟩
    by_cases he : e ∈ A ∪ B
    · rcases he with he | he
      · simp [ha e he]
      rw [htb e he,← hb e he]
      exact h₁ e
    rw [hu e he]
    exact ht e

theorem cycleMass_pair_switch (A B : Set E) :
    (∑ P, ∑ R, cycleMass s d J P *
      cycleMass s d (fun e => if e ∈ A ∪ B then 0 else J e) R *
      ∑ ω, reserveWeight J ω *
        (if SeamMovable s d A B P (P ⊔ R ⊔ ω) then 1 else 0)) =
    (∑ P, cycleMass s d (fun e => if e ∈ B then 0 else J e) P) *
      ∑ R, cycleMass s d (fun e => if e ∈ A then 0 else J e) R := by
  let F (Q U P : E → Bool) : ℝ :=
    if (∀ e ∈ A ∪ B, P e = Q e) ∧ SeamMovable s d A B Q U then 1 else 0
  let G (Q _ P : E → Bool) : ℝ :=
    if (∀ e ∈ A, P e = Q e) ∧ (∀ e ∈ B, P e = false) then 1 else 0
  let H (f : (E → Bool) → (E → Bool) → (E → Bool) → ℝ) :=
    ∑ P, ∑ R, cycleMass s d J P * cycleMass s d J R *
      ∑ ω, reserveWeight J ω * f (exteriorSpinXor P R) (P ⊔ R ⊔ ω) P
  have hfg : H F = H G := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (prod_pos fun e (_ : e ∈ univ) => Real.cosh_pos (J e)).ne')
    rw [show _ * H F = _ from sum_cycleMass_pair_allocation s d J F,
      show _ * H G = _ from sum_cycleMass_pair_allocation s d J G]
    refine sum_congr rfl fun Q _ => ?_
    split
    next hq =>
      refine congrArg _ (sum_congr rfl fun ω _ => congrArg _ ?_)
      exact sum_allocationWeight_switch s d hq le_sup_left A B
    rfl
  have eq (P R : E → Bool) (D : Set E) :
      (∀ e ∈ D, P e = exteriorSpinXor P R e) ↔ ∀ e ∈ D, R e = false := by
    refine forall_congr' fun e => forall_congr' fun _ => ?_
    change P e = (P e ^^ R e) ↔ R e = false
    cases P e <;> cases R e <;> decide
  refine Eq.trans ?_ (hfg.trans ?_)
  · refine sum_congr rfl fun P _ => sum_congr rfl fun R _ => ?_
    rw [cycleMass_zero_on s d J (A ∪ B) R]
    by_cases h : ∀ e ∈ A ∪ B, R e = false
    · rw [ite_eq_left h]
      refine congrArg _ (sum_congr rfl fun ω _ => congrArg _ ?_)
      have he := SeamMovable.congr s d (A := A) (B := B) (Q := P)
        (R := exteriorSpinXor P R) (U := P ⊔ R ⊔ ω) (U' := P ⊔ R ⊔ ω)
        ((eq P R B).mpr (fun e he => h e (Or.inr he))) (fun _ _ => rfl)
        (le_trans le_sup_left le_sup_left) (xor_le_union P R ω)
      have hx := (eq P R (A ∪ B)).mpr h
      unfold F
      split
      next hm => rw [ite_eq_left ⟨hx,he.mp hm⟩]
      next hm => rw [ite_eq_right (fun hh => hm (he.mpr hh.2))]
    simp only [F, (eq P R (A ∪ B)).not.mpr h, false_and, ↓reduceIte,
      ite_eq_right h, mul_zero, zero_mul, sum_const_zero]
  · rw [sum_mul_sum]
    refine sum_congr rfl fun P _ => sum_congr rfl fun R _ => ?_
    rw [cycleMass_zero_on,cycleMass_zero_on]
    simp only [G,eq,← sum_mul,sum_reserveWeight]
    split_ifs <;> simp_all only [mul_one,mul_zero,zero_mul] <;> tauto

end TFIMCKG
