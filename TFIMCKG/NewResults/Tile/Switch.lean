module

public import TFIMCKG.NewResults.Tile.Pool

/-!
# The separated comparator for a free tile

Appendix J.6.1, J.6.3 and J.8.1, L5178–5180, L5204–5211 and
L5287–5289. The free donor yields two comparisons at once.
The product of the source sums controls the first graph's failure
to connect, and is bounded by the joint-source weight times the free
partition. No monotonicity of the parity measure is used.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) {J : E → ℝ} (A B : V → SimonBit)

theorem sourceParityMass_sandwich (hJ : 0 ≤ J) :
    let H := simonSourceSum s d (Real.tanh ∘ J)
    H 0 * orderedMeasuredEventMass (sourceParityMass s d J (A+B)) (AdmitsSource s d B)
      ≤ H B * H A ∧ H B * H A ≤ H 0 * H (A+B) := by
  intro H
  have hp (U : E → Bool) :
      (∑ ω, reserveWeight J ω * (if AdmitsSource s d B (U ⊔ ω) then 1 else 0)) ≤ 1 := by
    refine le_trans (sum_le_sum fun ω _ =>
      mul_le_of_le_one_right (reserveWeight_nonneg J ω) ?_) (sum_reserveWeight J).le
    split <;> norm_num
  unfold H
  rw [← sourceParityMass_switch, ← sum_sourceParityMass, ← sum_sourceParityMass,
    sourceParityMass_zero,orderedMeasuredEventMass,sum_mul_sum,sum_mul_sum]
  constructor
  · refine sum_le_sum fun P _ => sum_le_sum fun R _ => ?_
    by_cases h : AdmitsSource s d B R
    · have hh (ω : E → Bool) : AdmitsSource s d B (P ⊔ R ⊔ ω) :=
        h.mono s d (le_trans le_sup_right le_sup_left)
      simp only [h,hh,ite_true,mul_one,sum_reserveWeight,le_refl]
    rw [ite_eq_right h,mul_zero]
    refine mul_nonneg (mul_nonneg (cycleMass_nonneg _ _ _ hJ _)
      (sourceParityMass_nonneg _ _ hJ _ _)) (sum_nonneg fun ω _ => ?_)
    exact mul_nonneg (reserveWeight_nonneg _ _) (ite_nonneg zero_le_one le_rfl)
  refine sum_le_sum fun P _ => sum_le_sum fun R _ => ?_
  exact mul_le_of_le_one_right (mul_nonneg (cycleMass_nonneg _ _ _ hJ _)
    (sourceParityMass_nonneg _ _ hJ _ _)) (hp _)

/-- Port sets include the exact time coordinate of each insertion. -/
def PortConnection (X Y : Set V) (P : E → Bool) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, fkIntrinsicConnected s d P x y

variable [Fintype V] {A B} {X Y : Set V}

theorem portConnection_of_not_admitsSource {P : E → Bool}
    (hA : ∀ v, A v ≠ 0 → v ∈ X) (hB : ∀ v, B v ≠ 0 → v ∈ Y)
    (hp : binaryIncidence s d (binaryBit ∘ P) = A+B)
    (hn : ¬ AdmitsSource s d B P) : PortConnection s d X Y P := by
  obtain ⟨c,hc⟩ := not_forall.mp (mt (exists_binaryIncidence_le_iff s d P B).mpr hn)
  have ht := (exists_binaryIncidence_le_iff s d P (A+B)).mp ⟨P,le_rfl,hp⟩ c
  simp only [Pi.add_apply,sum_add_distrib] at ht
  have ha : (∑ v with oddPart s d P v = c, A v) ≠ 0 :=
    fun hz => hc (by rw [hz,zero_add] at ht; exact ht)
  obtain ⟨x,hx,hu⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨y,hy,hv⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact ⟨x,hA x hu,y,hB y hv, Quotient.exact
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)⟩

theorem sourceParityMass_no_portConnection_le (hJ : 0 ≤ J)
    (hA : ∀ v, A v ≠ 0 → v ∈ X) (hB : ∀ v, B v ≠ 0 → v ∈ Y) :
    let H := simonSourceSum s d (Real.tanh ∘ J)
    H 0 * orderedMeasuredEventMass (sourceParityMass s d J (A+B))
      (fun P => ¬ PortConnection s d X Y P) ≤ H B * H A := by
  intro H
  refine le_trans ?_ (sourceParityMass_sandwich s d A B hJ).1
  refine mul_le_mul_of_nonneg_left ?_ (simonSourceSum_tanh_nonneg _ _ hJ _)
  unfold orderedMeasuredEventMass
  refine sum_le_sum fun P _ => ?_
  by_cases h : binaryIncidence s d (binaryBit ∘ P) = A+B
  · split
    next hn =>
      rw [ite_eq_left (by_contra fun ht => hn (portConnection_of_not_admitsSource s d hA hB h ht))]
    exact ite_nonneg (sourceParityMass_nonneg _ _ hJ _ _) le_rfl
  simp [sourceParityMass,h]

end TFIMCKG
