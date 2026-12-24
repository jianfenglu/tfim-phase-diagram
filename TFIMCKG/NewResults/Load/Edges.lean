module

public import TFIMCKG.NewResults.Load.EdgeSet
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Counting occupied bonds on a prescribed list

Appendix J.2.4, L4912. Sum the joint occupation estimate over all
r-element subsets of the list. Only a uniform upper bound on the bond
weights on the list is needed.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {E : Type} [Fintype E]

theorem choose_filter_eq_sum_subsets (I : Finset E) (Q : E → Bool) (r : ℕ) :
    (((I.filter (fun e => Q e = true)).card.choose r : ℕ) : ℝ) =
      ∑ U ∈ I.powersetCard r, if ∀ e ∈ U, Q e = true then (1:ℝ) else 0 := by
  have he : ((I.powersetCard r).filter (fun U => ∀ e ∈ U, Q e = true)) =
      (I.filter fun e => Q e = true).powersetCard r := by
    ext U
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_iff]
    grind
  rw [← Finset.sum_filter,he]
  simp [Finset.card_powersetCard]

theorem cycleMass_choose_filter {V : Type} [Fintype V] (s d : E → V)
    {J : E → ℝ} (hJ : 0 ≤ J) (I : Finset E) {u : ℝ} (hu : 0 ≤ u)
    (hb : ∀ e ∈ I, Real.tanh (J e) ≤ u) (r : ℕ) :
    ∑ Q, (cycleMass s d J Q / ∑ R, cycleMass s d J R) *
      (I.filter fun e => Q e = true).card.choose r ≤ (I.card * u)^r / (r.factorial : ℝ) := by
  simp_rw [choose_filter_eq_sum_subsets,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (U) (hU : U ∈ I.powersetCard r) :
      (∑ Q, (cycleMass s d J Q / ∑ R, cycleMass s d J R) *
        (if ∀ e ∈ U, Q e = true then (1:ℝ) else 0)) ≤ u^r := by
    obtain ⟨hUI,hc⟩ := Finset.mem_powersetCard.mp hU
    refine le_trans (le_of_eq ?_) ((cycleMass_contains_le s d hJ U).trans ?_)
    · rw [orderedMeasuredEventMass,Finset.sum_div]
      exact Finset.sum_congr rfl fun Q _ => by split <;> simp
    · rw [← hc,← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun e _ => ?_) (fun e h => hb e (hUI h))
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (hJ e)) (Real.cosh_pos _).le
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,mul_pow,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div r I.card) (pow_nonneg hu _)

variable {V : Type} [Fintype V] (s d : E → V)

theorem chargedShapes_filter_card (p Q : E → Bool) (I : Finset E) (A : (E → Bool) → Prop)
    (hA : ∀ P ∈ chargedShapes s d Q p, A P → ∃ e ∈ I, P e = true) :
    ((chargedShapes s d Q p).filter A).card ≤ (I.filter fun e => Q e = true).card := by
  have hs : ((chargedShapes s d Q p).filter A) ⊆
      (I.filter fun e => Q e = true).image (fun e => rootEdges s d Q (s e)) := by
    intro P hP
    obtain ⟨hp,ha⟩ := Finset.mem_filter.mp hP
    obtain ⟨e,hi,he⟩ := hA P hp ha
    have hr := rootEdges_of_mem_chargedShapes s d Q p hp he
    refine Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨hi,?_⟩,hr⟩
    exact Bool.le_iff_imp.mp (rootEdges_le s d Q (s e) e) (hr.symm ▸ he)
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem chargedShapes_choose_filter [inst : DecidableEq E] {J : E → ℝ} (hJ : 0 ≤ J) (p : E → Bool)
    (I : Finset E) {u : ℝ} (hu : 0 ≤ u) (hb : ∀ e ∈ I, Real.tanh (J e) ≤ u)
    (A : (E → Bool) → Prop)
    (hA : ∀ Q P, P ∈ chargedShapes s d Q p → A P → ∃ e ∈ I, P e = true) (r : ℕ) :
    ∑ Q, (cycleMass s d J Q / ∑ R, cycleMass s d J R) *
      ((chargedShapes s d Q p).filter A).card.choose r ≤ (I.card * u)^r / (r.factorial : ℝ) := by
  rw [Subsingleton.elim inst (fun a b : E => Classical.propDecidable (a = b))]
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  refine le_trans ?_ (cycleMass_choose_filter s d hJ I hu hb r)
  refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_
    (div_nonneg (cycleMass_nonneg _ _ _ hJ Q) (sum_cycleMass_pos _ _ _).le)
  exact Nat.cast_le.mpr (Nat.choose_le_choose _ (chargedShapes_filter_card s d p Q I A (hA Q)))

end TFIMCKG
