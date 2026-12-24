module

public import TFIMCKG.NewResults.Tile.JointCounts

/-!
# Conditional independence of the four currents and their donors

Appendix J.6.3, p. 131, L5204. The condition specifies the parities
of the joint counts. The events on the tile interiors and their free
donors can depend on the full integer counts, including even counts.
-/

public noncomputable section
namespace TFIMCKG.FourTiles
open Finset
open scoped Classical

variable {V E I : Type} [Fintype E] [Fintype I] (s d : E → V) (p q : I → V)
  (J : E → ℝ) (c : I → ℝ) (X : Fin 4 → I → Bool)

/-- Every joint pattern has the same conversion factor from the
high-temperature weight to the integer-current weight. -/
theorem jointCurrentMass_eq_configurationWeight :
    jointCurrentMass s d p q J c X =
      (∏ e, Real.cosh (coupling J c e)) * configurationWeight s d p q J c X := by
  have he : (∏ e : FourEdges E I, Real.cosh (coupling J c e)) =
      (∏ e, Real.cosh (J e))^4 * (∏ u, Real.cosh (c u))^4 := by
    simp only [FourEdges, Fintype.prod_sum_type, Fintype.prod_prod_type, coupling,
      prod_const, card_univ, Fintype.card_fin]
  rw [jointCurrentMass_eq, he]
  simp only [sourceCurrentZ_eq_sourceSum, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, configurationWeight, tileWeight]
  ring

/-- The probability of the observed joint sets, in exactly the normalization
of the sum over joint sets in J.6.2. The common free tile factors cancel. -/
theorem jointCurrentMass_div_neutralCurrentZ :
    jointCurrentMass s d p q J c X /
        neutralCurrentZ (src s q) (dst d p) (coupling J c) =
      configurationWeight s d p q J c X / total s d p q J c := by
  rw [jointCurrentMass_eq_configurationWeight, neutralCurrentZ_eq_sum_cycleMass,
    mul_div_mul_left _ _ (prod_pos fun _ _ => Real.cosh_pos _).ne', total]
  congr 3
  exact Subsingleton.elim _ _

/-- The manuscript's joint selection law, with all four free normalizers
removed from the numerator and denominator. -/
theorem jointCurrentMass_div_eq_correlation [Fintype V] :
    jointCurrentMass s d p q J c X /
        neutralCurrentZ (src s q) (dst d p) (coupling J c) =
      (jointWeight c X * ∏ i, tileCorrelation s d J (jointSource p q X i)) /
        ∑ Y, jointWeight c Y * ∏ i, tileCorrelation s d J (jointSource p q Y i) := by
  rw [jointCurrentMass_div_neutralCurrentZ, ← total_normalized,
    ← div_div_div_cancel_right₀ (pow_ne_zero 4 (neutral_pos (J := J) s d).ne')
      (configurationWeight s d p q J c X) (total s d p q J c)]
  rw [configurationWeight, mul_div_assoc]
  simp only [tileWeight, tileCorrelation, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin]

theorem jointCurrentMass_nonneg (hJ : 0 ≤ J) (hc : 0 ≤ c) :
    0 ≤ jointCurrentMass s d p q J c X :=
  tsum_nonneg fun N => ite_nonneg (neutralCurrentMass_nonneg _ _ _ (coupling_nonneg hJ hc) N) le_rfl

theorem sum_jointCurrentMass_div [Fintype V] :
    (∑ Y, jointCurrentMass s d p q J c Y /
      neutralCurrentZ (src s q) (dst d p) (coupling J c)) = 1 := by
  simp_rw [jointCurrentMass_div_neutralCurrentZ]
  rw [← sum_div, ← sum_cycleMass_eq]
  exact div_self (total_pos (J := J) (c := c) s d p q).ne'

theorem jointCurrentMass_div_pos_iff [Fintype V] :
    0 < jointCurrentMass s d p q J c X /
        neutralCurrentZ (src s q) (dst d p) (coupling J c) ↔
      0 < jointCurrentMass s d p q J c X :=
  div_pos_iff_of_pos_right (neutralCurrentZ_pos _ _ _)

theorem jointCurrentMass_pos_iff :
    0 < jointCurrentMass s d p q J c X ↔ 0 < configurationWeight s d p q J c X := by
  rw [jointCurrentMass_eq_configurationWeight,
    mul_pos_iff_of_pos_left (prod_pos fun _ _ => Real.cosh_pos _)]

/-- Under a positive selection all four source laws have positive denominators. -/
theorem sourceCurrentZ_pos_of_joint (hJ : 0 ≤ J) (hX : 0 < jointCurrentMass s d p q J c X)
    (i : Fin 4) : 0 < sourceCurrentZ s d J (jointSource p q X i) := by
  rw [jointCurrentMass_eq] at hX
  exact lt_of_le_of_ne (sourceCurrentZ_nonneg s d J _ hJ)
    (prod_ne_zero_iff.mp (right_ne_zero_of_mul hX.ne') i (mem_univ i)).symm

/-- The conditional product formula for all four interior count events. -/
theorem conditional_interior_events (hX : 0 < jointCurrentMass s d p q J c X)
    (F : Fin 4 → (E → ℕ) → Prop) :
    (∑' N, if jointSelection N = X ∧ ∀ i, F i (interiorCounts N i) then
        neutralCurrentMass (src s q) (dst d p) (coupling J c) N else 0) /
      jointCurrentMass s d p q J c X =
    ∏ i, (∑' P, if F i P then sourceCurrentMass s d J (jointSource p q X i) P else 0) /
      sourceCurrentZ s d J (jointSource p q X i) := by
  rw [jointCurrentMass_eq] at hX
  rw [(hasSum_joint_events s d p q J c X F).tsum_eq, jointCurrentMass_eq,
    mul_div_mul_left _ _ (left_ne_zero_of_mul hX.ne'), prod_div_distrib]

omit [Fintype I] in
private theorem hasSum_donor_events (G : Fin 4 → (E → ℕ) → Prop) :
    HasSum (fun D : Fin 4 → E → ℕ =>
      if ∀ i, G i (D i) then ∏ i, neutralCurrentMass s d J (D i) else 0)
      (∏ i, ∑' R, if G i R then neutralCurrentMass s d J R else 0) := by
  have hs (i : Fin 4) : Summable (fun R => if G i R then neutralCurrentMass s d J R else 0) :=
    (hasSum_neutralCurrentMass s d J).summable.indicator {R | G i R}
  refine (hasSum_prod_coordinates _ _ (fun i => (hs i).hasSum)).congr_fun fun D => ?_
  rw [Fintype.prod_ite_zero]
  split_ifs <;> rfl

/-- Joint mass with independent donors, summed over arbitrary separate
 events on the eight integer count lists. -/
theorem hasSum_joint_donor_events (F G : Fin 4 → (E → ℕ) → Prop) :
    HasSum (fun T : (FourEdges E I → ℕ) × (Fin 4 → E → ℕ) =>
      if (jointSelection T.1 = X ∧ ∀ i, F i (interiorCounts T.1 i)) ∧ ∀ i, G i (T.2 i) then
        neutralCurrentMass (src s q) (dst d p) (coupling J c) T.1 *
          ∏ i, neutralCurrentMass s d J (T.2 i) else 0)
      ((∑' N, if jointSelection N = X ∧ ∀ i, F i (interiorCounts N i) then
          neutralCurrentMass (src s q) (dst d p) (coupling J c) N else 0) *
        ∏ i, ∑' R, if G i R then neutralCurrentMass s d J R else 0) := by
  have he := (hasSum_joint_events s d p q J c X F).summable.hasSum
  refine (hasSum_real_pair he (hasSum_donor_events s d J G)).congr_fun fun T => ?_
  rw [ite_zero_mul_ite_zero]

/-- Conditioning on the joint selection alone has one free normalizer
for each independent donor. -/
theorem hasSum_joint_donors :
    HasSum (fun T : (FourEdges E I → ℕ) × (Fin 4 → E → ℕ) =>
      if jointSelection T.1 = X then
        neutralCurrentMass (src s q) (dst d p) (coupling J c) T.1 *
          ∏ i, neutralCurrentMass s d J (T.2 i) else 0)
      (jointCurrentMass s d p q J c X * (neutralCurrentZ s d J)^4) := by
  simpa only [jointCurrentMass, neutralCurrentZ, forall_const, and_true, ite_true,
    prod_const, card_univ, Fintype.card_fin] using
    hasSum_joint_donor_events s d p q J c X (fun _ _ => True) (fun _ _ => True)

/-- Under a positive joint pattern the eight laws are independent. The
first four have prescribed port sources and the donors are sourceless. -/
theorem conditional_current_events (hX : 0 < jointCurrentMass s d p q J c X)
    (F G : Fin 4 → (E → ℕ) → Prop) :
    (∑' T : (FourEdges E I → ℕ) × (Fin 4 → E → ℕ),
      if (jointSelection T.1 = X ∧ ∀ i, F i (interiorCounts T.1 i)) ∧ ∀ i, G i (T.2 i) then
        neutralCurrentMass (src s q) (dst d p) (coupling J c) T.1 *
          ∏ i, neutralCurrentMass s d J (T.2 i) else 0) /
      (jointCurrentMass s d p q J c X * (neutralCurrentZ s d J)^4) =
    (∏ i, (∑' P, if F i P then sourceCurrentMass s d J (jointSource p q X i) P else 0) /
      sourceCurrentZ s d J (jointSource p q X i)) *
    ∏ i, (∑' R, if G i R then neutralCurrentMass s d J R else 0) / neutralCurrentZ s d J := by
  rw [(hasSum_joint_donor_events s d p q J c X F G).tsum_eq, ← div_mul_div_comm,
    conditional_interior_events s d p q J c X hX F, prod_div_distrib (f := fun i =>
      ∑' R, if G i R then neutralCurrentMass s d J R else 0), prod_const, card_univ,
    Fintype.card_fin]

/-- In particular, each complete set of eight integer-count atoms has
the product probability under the conditional law. -/
theorem conditional_current_atoms (hX : 0 < jointCurrentMass s d p q J c X)
    (P R : Fin 4 → E → ℕ) :
    (∑' T : (FourEdges E I → ℕ) × (Fin 4 → E → ℕ),
      if jointSelection T.1 = X ∧ interiorCounts T.1 = P ∧ T.2 = R then
        neutralCurrentMass (src s q) (dst d p) (coupling J c) T.1 *
          ∏ i, neutralCurrentMass s d J (T.2 i) else 0) /
      (jointCurrentMass s d p q J c X * (neutralCurrentZ s d J)^4) =
    (∏ i, sourceCurrentMass s d J (jointSource p q X i) (P i) /
      sourceCurrentZ s d J (jointSource p q X i)) *
    ∏ i, neutralCurrentMass s d J (R i) / neutralCurrentZ s d J := by
  have he := conditional_current_events s d p q J c X hX
    (fun i N => N = P i) (fun i N => N = R i)
  simp only [and_assoc, ← funext_iff] at he
  refine he.trans (congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_)
    (prod_congr rfl fun i _ => ?_))
  · rw [tsum_eq_single (P i)]
    · simp
    intro n hn
    simp [hn]
  · rw [tsum_eq_single (R i)]
    · simp
    intro n hn
    simp [hn]

end TFIMCKG.FourTiles
