module

public import TFIMCKG.NewResults.Seams.Components
public import TFIMCKG.NewResults.Charge.Fourier

/-!
# Arbitrary source parities inside a free tile

Appendix J.6.1 and J.6.3, L5174–5180 and L5204–5211. Each port
insertion specifies a boundary in the binary incidence problem.
All vertex spins remain summed. We keep the unnormalized mass, so
zero source sums do not require exceptional conditioning rules.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

/-- The high-temperature weight with a given source vector. -/
def sourceParityMass (A : V → SimonBit) (P : E → Bool) : ℝ :=
  if binaryIncidence s d (binaryBit ∘ P) = A then
    simonWeight (Real.tanh ∘ J) (binaryBit ∘ P) else 0

@[simp] theorem sourceParityMass_zero : sourceParityMass s d J 0 = cycleMass s d J := rfl

theorem sum_sourceParityMass (A : V → SimonBit) :
    ∑ P, sourceParityMass s d J A P = simonSourceSum s d (Real.tanh ∘ J) A := by
  let B : Bool ≃ SimonBit :=
    ⟨binaryBit, fun b => decide (b = 1), by intro b; cases b <;> decide,
      by intro b; rcases simonBit_eq_zero_or_one b with rfl | rfl <;> decide⟩
  unfold simonSourceSum
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl E) B) _ _ fun P => ?_
  rw [sourceParityMass,binaryIncidence_eq_simonFlow]
  rfl

theorem sourceParityMass_eq (A : V → SimonBit) (P : E → Bool) :
    sourceParityMass s d J A P =
      if binaryIncidence s d (binaryBit ∘ P) = A then
        ∏ e, (if P e then Real.tanh (J e) else 1) else 0 := by
  unfold sourceParityMass
  split
  · refine prod_congr rfl fun e _ => ?_
    cases he : P e <;> simp [he,simonLocalWeight]
  rfl

variable {J}

theorem sourceParityMass_nonneg (hJ : 0 ≤ J) (A : V → SimonBit) (P : E → Bool) :
    0 ≤ sourceParityMass s d J A P := by
  rw [sourceParityMass_eq]
  refine ite_nonneg (prod_nonneg fun e _ => ite_nonneg ?_ zero_le_one) le_rfl
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (hJ e)) (Real.cosh_pos _).le

theorem simonSourceSum_tanh_nonneg (hJ : 0 ≤ J) (A : V → SimonBit) :
    0 ≤ simonSourceSum s d (Real.tanh ∘ J) A := by
  rw [← sum_sourceParityMass]
  exact sum_nonneg fun P _ => sourceParityMass_nonneg s d hJ A P

/-- The port source is achievable inside the specified support. -/
def AdmitsSource (A : V → SimonBit) (U : E → Bool) :=
  ∃ T : E → Bool, T ≤ U ∧ binaryIncidence s d (binaryBit ∘ T) = A

theorem AdmitsSource.mono {A : V → SimonBit} {U U' : E → Bool}
    (ha : AdmitsSource s d A U) (hu : U ≤ U') : AdmitsSource s d A U' := by
  obtain ⟨T,ht,he⟩ := ha
  exact ⟨T,ht.trans hu,he⟩

/-- Unnormalized assignment of the first parity on the support. -/
def sourceAllocation (A : V → SimonBit) (U P : E → Bool) : ℝ :=
  if binaryIncidence s d (binaryBit ∘ P) = A then
    ∏ e, if U e then 1 / 2 else if P e then 0 else 1
  else 0

theorem sum_sourceAllocation (A : V → SimonBit) (U : E → Bool) :
    (∑ P, sourceAllocation s d A U P) =
      (∑ P, allocationWeight s d U P) * (if AdmitsSource s d A U then 1 else 0) := by
  by_cases ha : AdmitsSource s d A U
  · rw [ite_eq_left ha,mul_one]
    obtain ⟨T,ht,he⟩ := ha
    have hi : Function.Involutive (fun P => exteriorSpinXor P T) :=
      fun P => ((exterior_spin_xor_relation _ P T).mpr rfl).symm
    symm
    refine Fintype.sum_equiv (hi.toPerm _) _ _ fun P => ?_
    rw [show (hi.toPerm _) P = exteriorSpinXor P T from rfl, sourceAllocation,
      binaryIncidence_xor,he,add_eq_right,allocationWeight]
    split
    · refine prod_congr rfl fun e _ => ?_
      by_cases h : U e = true
      · rw [ite_eq_left h,ite_eq_left h]
      have hf := (show ∀ a b : Bool, a ≤ b → b ≠ true → a = false by decide) _ _ (ht e) h
      simp [exteriorSpinXor,hf]
    rfl
  rw [ite_eq_right ha,mul_zero]
  refine sum_eq_zero fun P _ => ?_
  unfold sourceAllocation
  split
  next hp =>
    have hn : ¬ P ≤ U := fun hl => ha ⟨P,hl,hp⟩
    obtain ⟨e,he⟩ := not_forall.mp (show ¬ ∀ e, P e ≤ U e from hn)
    refine prod_eq_zero (mem_univ e) ?_
    cases h : U e <;> cases h' : P e <;> simp_all only [Bool.false_eq_true,
      ↓reduceIte,le_refl,not_true_eq_false,Bool.false_le]
  rfl

end TFIMCKG
