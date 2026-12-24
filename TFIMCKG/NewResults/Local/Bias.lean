module

public import TFIMCKG.NewResults.Local.Sources

/-!
# Cycle weights with a fixed exterior

For Appendix J.9.4, p. 141, L5402–L5407. Removing the prescribed exterior
by XOR leaves its incidence as the interior source. This identity holds for
arbitrary signs, so it applies both to the original mass and to its twist.
-/

public section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V)

/-- Split off the weight of the exterior. Setting all exterior couplings
to zero kills the translated configurations with a mismatched exterior. -/
theorem cycleMass_exterior_eq_source (J : E → ℝ) (D : Set E) (R : E → Bool) :
    let Jd := fun e => if e ∈ D then J e else 0
    let X := fun e => if e ∈ D then false else R e
    orderedMeasuredEventMass (cycleMass s d J) (fun Q => ∀ e, e ∉ D → Q e = R e) =
      simonWeight (Real.tanh ∘ J) (binaryBit ∘ X) *
        simonSourceSum s d (Real.tanh ∘ Jd) (binaryIncidence s d (binaryBit ∘ X)) := by
  intro Jd X
  let B : Bool ≃ SimonBit :=
    ⟨binaryBit, fun b => decide (b = 1), by intro b; cases b <;> decide,
      by intro b; rcases simonBit_eq_zero_or_one b with rfl | rfl <;> decide⟩
  have hi : Function.Involutive (fun Q => exteriorSpinXor Q X) :=
    fun Q => ((exterior_spin_xor_relation _ Q X).mpr rfl).symm
  let T := (hi.toPerm _).trans (Equiv.arrowCongr (Equiv.refl E) B)
  rw [orderedMeasuredEventMass, simonSourceSum, Finset.mul_sum]
  refine Fintype.sum_equiv T _ _ fun Q => ?_
  rw [show T Q = binaryBit ∘ exteriorSpinXor Q X by rfl,
    ← binaryIncidence_eq_simonFlow, binaryIncidence_xor, add_eq_right]
  by_cases hQ : ∀ e, e ∉ D → Q e = R e
  · rw [ite_eq_left hQ, cycleMass, mul_ite, mul_zero]
    split
    · rw [simonWeight, simonWeight, simonWeight, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ D
      · simp [X, Jd, he, simonLocalWeight, exteriorSpinXor]
      · simp [X, he, hQ e he, simonLocalWeight, exteriorSpinXor]
    · rfl
  · rw [ite_eq_right hQ]
    push Not at hQ
    obtain ⟨e, he, hne⟩ := hQ
    have ht : exteriorSpinXor Q X e = true := by simp [exteriorSpinXor, X, he, hne]
    have hz : simonWeight (Real.tanh ∘ Jd) (binaryBit ∘ exteriorSpinXor Q X) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      simp [simonLocalWeight, ht, Jd, he]
    rw [hz, ite_self, mul_zero]

variable {J : E → ℝ}

/-- The exterior sign disappears on taking absolute values. -/
private theorem abs_simonWeight_twist (hJ : 0 ≤ J) (p X : E → Bool) :
    |simonWeight (Real.tanh ∘ (sheetSign p * J)) (binaryBit ∘ X)| =
      simonWeight (Real.tanh ∘ J) (binaryBit ∘ X) := by
  rw [simonWeight, simonWeight, Finset.abs_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  have ht : 0 ≤ Real.tanh (J e) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (hJ e)) (Real.cosh_pos _).le
  cases hx : X e <;> cases hp : p e <;>
    simp [simonLocalWeight, hx, hp, sheetSign, Real.tanh_neg, abs_of_nonneg ht]

/-- Uniform bound on the signed mass of each exterior event by the free
twist ratio of the interior times the unsigned mass of the same event. -/
theorem abs_cycleMass_exterior_le [Fintype V] [DecidableEq V]
    (hJ : 0 ≤ J) (D : Set E) (p R : E → Bool) :
    let Jd := fun e => if e ∈ D then J e else 0
    let A := fun Q : E → Bool => ∀ e, e ∉ D → Q e = R e
    |orderedMeasuredEventMass (cycleMass s d (sheetSign p * J)) A| ≤
      signedRatio s d Jd p * orderedMeasuredEventMass (cycleMass s d J) A := by
  intro Jd A
  have hd : 0 ≤ Jd := fun e => ite_nonneg (hJ e) le_rfl
  have he : (fun e => if e ∈ D then (sheetSign p * J) e else 0) = sheetSign p * Jd := by
    funext e
    simp only [Pi.mul_apply, Jd, mul_ite, mul_zero]
  unfold A
  rw [cycleMass_exterior_eq_source, cycleMass_exterior_eq_source, he, abs_mul,
    mul_left_comm (signedRatio s d Jd p), ← abs_simonWeight_twist hJ p]
  exact mul_le_mul_of_nonneg_left (abs_simonSourceSum_sheetSign_mul_le s d hd p _) (abs_nonneg _)

end TFIMCKG
