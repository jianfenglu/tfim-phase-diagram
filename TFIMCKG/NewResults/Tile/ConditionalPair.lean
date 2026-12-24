module

public import TFIMCKG.NewResults.Tile.Conditional
public import TFIMCKG.NewResults.Tile.PortCurrent

/-!
# The conditional port switch on a prescribed joint pattern

Appendix J.6.3, p. 131, L5204–5209. Each local test can depend jointly
on its interior current and its independent donor. Use the actual
integer support of their sum to test whether a switch is feasible.
-/

public noncomputable section
namespace TFIMCKG.FourTiles
open Finset
open scoped Classical

variable {V E I : Type} [Fintype E] [Fintype I] (s d : E → V) (p q : I → V)
  (J : E → ℝ) (c : I → ℝ) (X : Fin 4 → I → Bool)

omit [Fintype I] in
private theorem hasSum_currentPair (A : V → SimonBit) :
    HasSum (fun U : (E → ℕ) × (E → ℕ) =>
      sourceCurrentMass s d J A U.1 * neutralCurrentMass s d J U.2)
      (sourceCurrentZ s d J A * neutralCurrentZ s d J) :=
  hasSum_real_pair (hasSum_sourceCurrentMass s d J A).summable.hasSum
    (hasSum_neutralCurrentMass s d J).summable.hasSum

/-- Each event may depend on both counts in the corresponding tile. -/
theorem hasSum_joint_pair_events (H : Fin 4 → (E → ℕ) → (E → ℕ) → Prop) :
    HasSum (fun T : (FourEdges E I → ℕ) × (Fin 4 → E → ℕ) =>
      if jointSelection T.1 = X ∧ ∀ i, H i (interiorCounts T.1 i) (T.2 i) then
        neutralCurrentMass (src s q) (dst d p) (coupling J c) T.1 *
          ∏ i, neutralCurrentMass s d J (T.2 i) else 0)
      (((∏ u, Real.cosh (c u))^4 * jointWeight c X) *
        ∏ i, ∑' U : (E → ℕ) × (E → ℕ), if H i U.1 U.2 then
          sourceCurrentMass s d J (jointSource p q X i) U.1 * neutralCurrentMass s d J U.2
          else 0) := by
  have hs (i : Fin 4) : Summable (fun U : (E → ℕ) × (E → ℕ) =>
      if H i U.1 U.2 then
        sourceCurrentMass s d J (jointSource p q X i) U.1 * neutralCurrentMass s d J U.2
      else 0) :=
    (hasSum_currentPair s d J (jointSource p q X i)).summable.indicator {U | H i U.1 U.2}
  have hi := hasSum_prod_coordinates _ _ (fun i => (hs i).hasSum)
  let e := (Equiv.sumArrowEquivProdArrow (Fin 4 × E) (Fin 4 × I) ℕ).trans
    ((Equiv.curry (Fin 4) E ℕ).prodCongr (Equiv.curry (Fin 4) I ℕ)) |>.trans
    (Equiv.prodComm _ _)
  let a := Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => E → ℕ) (fun _ => E → ℕ)
  let b := ((e.prodCongr (Equiv.refl (Fin 4 → E → ℕ))).trans (Equiv.prodAssoc _ _ _)).trans
    ((Equiv.refl _).prodCongr a.symm)
  have ht := b.hasSum_iff.mpr (hasSum_real_pair (hasSum_jointCounts c X) hi)
  refine ht.congr_fun fun T => ?_
  symm
  change (if jointSelection T.1 = X then ∏ i, ∏ u, c u ^ T.1 (.inr (i,u)) /
    (T.1 (.inr (i,u))).factorial else 0) *
      (∏ i, if H i (interiorCounts T.1 i) (T.2 i) then
        sourceCurrentMass s d J (jointSource p q X i) (interiorCounts T.1 i) *
          neutralCurrentMass s d J (T.2 i) else 0) = _
  rw [Fintype.prod_ite_zero, ite_zero_mul_ite_zero, neutralCurrentMass_factor,
    prod_mul_distrib, mul_assoc]
  by_cases hx : jointSelection T.1 = X
  · rw [hx]
    split_ifs <;> rfl
  simp only [hx, false_and, ite_false]

/-- Given the joint selection, the four paired events are independent. -/
theorem conditional_pair_events (hX : 0 < jointCurrentMass s d p q J c X)
    (H : Fin 4 → (E → ℕ) → (E → ℕ) → Prop) :
    (∑' T : (FourEdges E I → ℕ) × (Fin 4 → E → ℕ),
      if jointSelection T.1 = X ∧ ∀ i, H i (interiorCounts T.1 i) (T.2 i) then
        neutralCurrentMass (src s q) (dst d p) (coupling J c) T.1 *
          ∏ i, neutralCurrentMass s d J (T.2 i) else 0) /
      (jointCurrentMass s d p q J c X * (neutralCurrentZ s d J)^4) =
    ∏ i, (∑' U : (E → ℕ) × (E → ℕ), if H i U.1 U.2 then
        sourceCurrentMass s d J (jointSource p q X i) U.1 * neutralCurrentMass s d J U.2 else 0) /
      (sourceCurrentZ s d J (jointSource p q X i) * neutralCurrentZ s d J) := by
  rw [jointCurrentMass_eq] at hX
  rw [(hasSum_joint_pair_events s d p q J c X H).tsum_eq, jointCurrentMass_eq,
    mul_assoc _ (∏ i, sourceCurrentZ s d J (jointSource p q X i)),
    mul_div_mul_left _ _ (left_ne_zero_of_mul hX.ne'), prod_div_distrib,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

variable [Fintype V]

/-- Marginal on a specified tile, summing out all the other currents. -/
theorem conditional_pair_event (hX : 0 < jointCurrentMass s d p q J c X)
    (i : Fin 4) (H : (E → ℕ) → (E → ℕ) → Prop) :
    (∑' T : (FourEdges E I → ℕ) × (Fin 4 → E → ℕ),
      if jointSelection T.1 = X ∧ H (interiorCounts T.1 i) (T.2 i) then
        neutralCurrentMass (src s q) (dst d p) (coupling J c) T.1 *
          ∏ j, neutralCurrentMass s d J (T.2 j) else 0) /
      (jointCurrentMass s d p q J c X * (neutralCurrentZ s d J)^4) =
    (∑' U : (E → ℕ) × (E → ℕ), if H U.1 U.2 then
        sourceCurrentMass s d J (jointSource p q X i) U.1 * neutralCurrentMass s d J U.2 else 0) /
      (sourceCurrentZ s d J (jointSource p q X i) * neutralCurrentZ s d J) := by
  have he := conditional_pair_events s d p q J c X hX (fun j P R => j = i → H P R)
  simp only [forall_eq] at he
  refine he.trans ?_
  rw [prod_eq_single i]
  · simp only [true_implies]
  · intro j _ hji
    have hz := hX.ne'
    rw [jointCurrentMass_eq] at hz
    have hj := prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) j (mem_univ j)
    simp only [hji, false_implies, ite_true,
      (hasSum_currentPair s d J (jointSource p q X j)).tsum_eq,
      div_self (mul_ne_zero hj (neutralCurrentZ_pos s d J).ne')]
  · simp

/-- The conditional probability of admissibility of the outgoing marks
for the pooled integer support of one specified tile. -/
theorem conditional_port_switch (hJ : 0 ≤ J) (hX : 0 < jointCurrentMass s d p q J c X)
    (i : Fin 4) :
    (∑' T : (FourEdges E I → ℕ) × (Fin 4 → E → ℕ),
      if jointSelection T.1 = X ∧
          AdmitsSource s d (outgoing q X i) (integerSupport (interiorCounts T.1 i + T.2 i))
      then neutralCurrentMass (src s q) (dst d p) (coupling J c) T.1 *
        ∏ j, neutralCurrentMass s d J (T.2 j) else 0) /
      (jointCurrentMass s d p q J c X * (neutralCurrentZ s d J)^4) =
    tileCorrelation s d J (incoming p X i) * tileCorrelation s d J (outgoing q X i) /
      tileCorrelation s d J (jointSource p q X i) := by
  refine (conditional_pair_event s d p q J c X hX i
    (fun P R => AdmitsSource s d (outgoing q X i) (integerSupport (P+R)))).trans ?_
  have h := portCurrent_switch s d J (incoming p X i) (outgoing q X i)
    (sourceCurrentZ_pos_of_joint s d p q J c X hJ hX i)
  simpa only [jointSource, mul_ite_zero, mul_one] using h

/-- Count the outgoing marks by their original joint indices, including
separate marks at a common endpoint if the port map is noninjective. -/
theorem admitsSource_outgoing_iff_even (i : Fin 4) (U : E → Bool) :
    AdmitsSource s d (outgoing q X i) U ↔
      ∀ k : OddPart s d U, Even #{u | oddPart s d U (q u) = k ∧ X i u = true} := by
  unfold AdmitsSource
  rw [exists_binaryIncidence_le_iff]
  refine forall_congr' fun k => ?_
  rw [← binaryFiberSum_apply, outgoing, ← binaryFiberSum_comp, binaryFiberSum_apply]
  simp only [Function.comp_apply, binaryBit, sum_boole, ZMod.natCast_eq_zero_iff_even,
    filter_filter]

/-- Given any joint selection of positive probability, the chance that
every support component contains evenly many marked outgoing endpoints
is the product of the two separate tile correlations divided by the
joint-source correlation. The denominator sums precisely the conditioning
event against the full factorial law, donors included. -/
theorem conditional_port_even (hJ : 0 ≤ J)
    (hX : 0 < jointCurrentMass s d p q J c X /
      neutralCurrentZ (src s q) (dst d p) (coupling J c)) (i : Fin 4) :
    (∑' T : (FourEdges E I → ℕ) × (Fin 4 → E → ℕ),
      if jointSelection T.1 = X ∧
          (let U := integerSupport (interiorCounts T.1 i + T.2 i)
           ∀ k : OddPart s d U, Even #{u | oddPart s d U (q u) = k ∧ X i u = true})
      then neutralCurrentMass (src s q) (dst d p) (coupling J c) T.1 *
        ∏ j, neutralCurrentMass s d J (T.2 j) else 0) /
      (∑' T : (FourEdges E I → ℕ) × (Fin 4 → E → ℕ),
        if jointSelection T.1 = X then
          neutralCurrentMass (src s q) (dst d p) (coupling J c) T.1 *
            ∏ j, neutralCurrentMass s d J (T.2 j) else 0) =
    tileCorrelation s d J (incoming p X i) * tileCorrelation s d J (outgoing q X i) /
      tileCorrelation s d J (jointSource p q X i) := by
  rw [(hasSum_joint_donors s d p q J c X).tsum_eq]
  have hp := (jointCurrentMass_div_pos_iff s d p q J c X).mp hX
  simpa only [admitsSource_outgoing_iff_even] using
    conditional_port_switch s d p q J c X hJ hp i

/-- The four conditional switch probabilities multiply before averaging
over the joint sets. -/
theorem conditional_four_switches (hJ : 0 ≤ J) (hX : 0 < jointCurrentMass s d p q J c X) :
    (∑' T : (FourEdges E I → ℕ) × (Fin 4 → E → ℕ),
      if jointSelection T.1 = X ∧ ∀ i,
          AdmitsSource s d (outgoing q X i) (integerSupport (interiorCounts T.1 i + T.2 i))
      then neutralCurrentMass (src s q) (dst d p) (coupling J c) T.1 *
        ∏ j, neutralCurrentMass s d J (T.2 j) else 0) /
      (jointCurrentMass s d p q J c X * (neutralCurrentZ s d J)^4) =
    ∏ i, tileCorrelation s d J (incoming p X i) * tileCorrelation s d J (outgoing q X i) /
      tileCorrelation s d J (jointSource p q X i) := by
  refine (conditional_pair_events s d p q J c X hX
    (fun i P R => AdmitsSource s d (outgoing q X i) (integerSupport (P+R)))).trans ?_
  refine prod_congr rfl fun i _ => ?_
  have h := portCurrent_switch s d J (incoming p X i) (outgoing q X i)
    (sourceCurrentZ_pos_of_joint s d p q J c X hJ hX i)
  simpa only [jointSource, mul_ite_zero, mul_one] using h

end TFIMCKG.FourTiles
