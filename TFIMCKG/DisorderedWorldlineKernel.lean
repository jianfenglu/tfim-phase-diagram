module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
/-! Common, positive conditional kernels for two finite joint complex
worldline laws with different exterior factors. No sign assumption on the
exterior factor, and no factor involving its norm, enters the identities. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

section
variable {A B : Type*} [Fintype A] [Fintype B]

def disorderedWorldlineQ (W : A → B → ℝ) (b : B) : ℝ := ∑ a, W a b

def disorderedWorldlineProb (W : A→B→ℝ) (a : A) (b : B) : ℝ :=
  W a b / disorderedWorldlineQ W b

def disorderedWorldlineCondition (W : A→B→ℝ) (F : A→B→ℂ) (b : B) : ℂ :=
  ∑ a, (disorderedWorldlineProb W a b : ℂ)*F a b

def disorderedWorldlineMass (W : A→B→ℝ) (C : B→ℂ) : ℂ :=
  ∑ b, (disorderedWorldlineQ W b : ℂ) * C b

def disorderedWorldlineAverage (W : A→B→ℝ) (C : B→ℂ) (F : A→B→ℂ) : ℂ :=
  (∑ b, ∑ a, (W a b : ℂ) * C b * F a b) / disorderedWorldlineMass W C

theorem disorderedWorldlineProb_nonneg (W : A→B→ℝ) (hW : ∀ a b, 0≤W a b)
    (a : A) (b : B) :
    0≤disorderedWorldlineProb W a b :=
  div_nonneg (hW a b) (Finset.sum_nonneg fun z _ => hW z b)

theorem disorderedWorldlineProb_sum (W : A→B→ℝ)
    (hW : ∀ b, 0<disorderedWorldlineQ W b) (b : B) :
    ∑ a, disorderedWorldlineProb W a b=1 := by
  unfold disorderedWorldlineProb
  rw [←Finset.sum_div,←disorderedWorldlineQ]
  exact div_self (hW b).ne'

theorem disorderedWorldlineCondition_norm_le (W : A→B→ℝ)
    (hW : ∀ a b, 0≤W a b) (hq : ∀ b, 0<disorderedWorldlineQ W b)
    (F : A→B→ℂ) (M : ℝ) (hM : ∀ a b, ‖F a b‖≤M) (b : B) :
    ‖disorderedWorldlineCondition W F b‖≤M := by
  unfold disorderedWorldlineCondition
  calc
    _ ≤ ∑ a, ‖(disorderedWorldlineProb W a b : ℂ)*F a b‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a, disorderedWorldlineProb W a b * M := by
      apply Finset.sum_le_sum
      intro a _
      have h := disorderedWorldlineProb_nonneg W hW a b
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h]
      exact mul_le_mul_of_nonneg_left (hM a b) h
    _ = _ := by rw [←Finset.sum_mul,disorderedWorldlineProb_sum W hq,one_mul]

theorem disorderedWorldlineAverage_conditional (W : A→B→ℝ) (C : B→ℂ)
    (hq : ∀ b, 0<disorderedWorldlineQ W b) (F : A→B→ℂ) :
    disorderedWorldlineAverage W C F =
      (∑ b, (disorderedWorldlineQ W b : ℂ)*C b*disorderedWorldlineCondition W F b) /
      disorderedWorldlineMass W C := by
  unfold disorderedWorldlineAverage disorderedWorldlineCondition
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold disorderedWorldlineProb
  push_cast
  field_simp [(Complex.ofReal_ne_zero.mpr (hq b).ne')]

theorem disorderedWorldlineCondition_const (W : A→B→ℝ)
    (hq : ∀ b, 0<disorderedWorldlineQ W b) (F : B→ℂ) (b : B) :
    disorderedWorldlineCondition W (fun _ b=>F b) b=F b := by
  unfold disorderedWorldlineCondition
  rw [←Finset.sum_mul, ←Complex.ofReal_sum,disorderedWorldlineProb_sum W hq,Complex.ofReal_one,one_mul]

theorem disorderedWorldlineAverage_reproduces (W : A→B→ℝ) (C : B→ℂ)
    (hq : ∀ b, 0<disorderedWorldlineQ W b) (F : A→B→ℂ) :
    disorderedWorldlineAverage W C F =
      disorderedWorldlineAverage W C (fun _ b=>disorderedWorldlineCondition W F b) := by
  rw [disorderedWorldlineAverage_conditional W C hq F,
    disorderedWorldlineAverage_conditional W C hq (fun _ b=>disorderedWorldlineCondition W F b)]
  congr 1
  exact Finset.sum_congr rfl (fun b _=>by rw [disorderedWorldlineCondition_const W hq])

theorem disorderedWorldlineAverage_one (W : A→B→ℝ) (C : B→ℂ)
    (hq : ∀ b, 0<disorderedWorldlineQ W b) (hZ : disorderedWorldlineMass W C≠0) :
    disorderedWorldlineAverage W C (fun _ _=>1)=1 := by
  rw [disorderedWorldlineAverage_conditional W C hq]
  simp_rw [disorderedWorldlineCondition_const W hq (fun _=>1),mul_one]
  exact div_self hZ

/-- Exact boundary marginal control in Lemma 2.2: signed/complex
normalization is retained, rather than estimated by its absolute mass. -/
theorem disorderedWorldlineAverage_boundary_control
    (W : A→B→ℝ) (C : B→ℂ)
    (hW : ∀ a b, 0≤W a b) (hq : ∀ b, 0<disorderedWorldlineQ W b)
    (F : A→B→ℂ) (M L : ℝ) (hM : ∀ a b, ‖F a b‖≤M)
    (hB : ∀ G : B→ℂ, (∀ b, ‖G b‖≤M) →
      ‖disorderedWorldlineAverage W C (fun _ b=>G b)‖≤L) :
    ‖disorderedWorldlineAverage W C F‖≤L := by
  rw [disorderedWorldlineAverage_reproduces W C hq]
  exact hB _ (disorderedWorldlineCondition_norm_le W hW hq F M hM)

end
end TFIMCKG
