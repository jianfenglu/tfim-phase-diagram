module

public import TFIMCKG.NewResults.Tile.JointSource
public import TFIMCKG.NewResults.Tile.Separated

/-!
# The joint parity law of an integer current on a four-tile ring

Appendix J.6.2–3, pp. 130–131, L5188–5195 and L5204. Retain all
interior counts, observe only the parity of each joint count, and sum
out the remaining joint information. The series identities hold even
for a joint pattern of zero mass.
-/

@[expose] public noncomputable section
namespace TFIMCKG.FourTiles
open Finset
open scoped Classical

variable {V E I : Type}

/-- Parity selection on the four sets of joint bonds. -/
def jointSelection (N : FourEdges E I → ℕ) : Fin 4 → I → Bool :=
  (join.symm (integerParity N)).1

/-- The original counts on the internal bonds of one tile. -/
def interiorCounts (N : FourEdges E I → ℕ) (i : Fin 4) (e : E) := N (.inl (i,e))

variable [Fintype E] [Fintype I] (s d : E → V) (p q : I → V)
  (J : E → ℝ) (c : I → ℝ) (X : Fin 4 → I → Bool)

/-- Unnormalized weight of a joint pattern under the full factorial law. -/
def jointCurrentMass : ℝ :=
  ∑' N, if jointSelection N = X then
    neutralCurrentMass (src s q) (dst d p) (coupling J c) N else 0

/-- At fixed joint counts, the interior constraints see only their parities. -/
theorem neutralCurrentMass_factor (N : FourEdges E I → ℕ) :
    neutralCurrentMass (src s q) (dst d p) (coupling J c) N =
      (∏ i : Fin 4, ∏ u : I, c u ^ N (.inr (i,u)) / (N (.inr (i,u))).factorial) *
        ∏ i, sourceCurrentMass s d J (jointSource p q (jointSelection N) i)
          (interiorCounts N i) := by
  have he : integerParity N = join (jointSelection N, fun i => integerParity (interiorCounts N i)) :=
    (join.apply_symm_apply _).symm
  unfold sourceCurrentMass
  rw [neutralCurrentMass, he, even_join_iff, Fintype.prod_ite_zero, Fintype.prod_sum_type,
    Fintype.prod_prod_type, Fintype.prod_prod_type, mul_ite_zero]
  split
  · rw [mul_comm]
    rfl
  rfl

/-- Joint couplings zero give four independent neutral donor weights.
Nonzero donor counts on any deleted joint have zero mass. -/
theorem neutralCurrentMass_donors (N : FourEdges E I → ℕ) :
    neutralCurrentMass (src s q) (dst d p) (coupling J 0) N =
      if ∀ i u, N (.inr (i,u)) = 0 then
        ∏ i, neutralCurrentMass s d J (interiorCounts N i) else 0 := by
  rw [neutralCurrentMass_factor]
  by_cases hz : ∀ i u, N (.inr (i,u)) = 0
  · have he (i : Fin 4) : binaryBit ∘ jointSelection N i = 0 := by
      funext u
      change binaryBit (integerParity N (.inr (i,u))) = 0
      rw [binaryBit_integerParity, hz, Nat.cast_zero]
    rw [ite_eq_left hz]
    simp only [hz, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      prod_const_one, one_mul, jointSource, incoming, outgoing, he, map_zero, add_zero,
      sourceCurrentMass_zero]
  obtain ⟨i, hi⟩ := not_forall.mp hz
  obtain ⟨u, hu⟩ := not_forall.mp hi
  rw [ite_eq_right hz, prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ u)
    (by simp [zero_pow hu])), zero_mul]

omit [Fintype E] in
private theorem hasSum_jointRow (Y : I → Bool) :
    HasSum (fun n : I → ℕ => if integerParity n = Y then
      ∏ u, c u ^ n u / (n u).factorial else 0)
      ((∏ u, Real.cosh (c u)) * simonWeight (Real.tanh ∘ c) (binaryBit ∘ Y)) := by
  have h := hasSum_prod_coordinates
    (fun u (n : ℕ) => if decide (Odd n) = Y u then c u ^ n / n.factorial else 0)
    (fun u => Real.cosh (c u) * (if Y u then Real.tanh (c u) else 1))
    (fun u => hasSum_count_parity (c u) (Y u))
  have he (u : I) : (if Y u then Real.tanh (c u) else 1) =
      simonLocalWeight ((Real.tanh ∘ c) u) ((binaryBit ∘ Y) u) := by
    cases hx : Y u <;> simp [hx, simonLocalWeight]
  simpa only [Fintype.prod_ite_zero, he, prod_mul_distrib, simonWeight, funext_iff,
    integerParity] using h

omit [Fintype E] in
/-- Sum the joint factorial weights with every observed parity prescribed. -/
theorem hasSum_jointCounts :
    HasSum (fun U : Fin 4 → I → ℕ =>
      if (fun i => integerParity (U i)) = X then ∏ i, ∏ u, c u ^ U i u / (U i u).factorial
      else 0) ((∏ u, Real.cosh (c u))^4 * jointWeight c X) := by
  have ht := hasSum_prod_coordinates
    (fun i (n : I → ℕ) => if integerParity n = X i then
      ∏ u, c u ^ n u / (n u).factorial else 0)
    (fun i => (∏ u, Real.cosh (c u)) * simonWeight (Real.tanh ∘ c) (binaryBit ∘ X i))
    (fun i => hasSum_jointRow c (X i))
  simp only [Fintype.prod_ite_zero, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin] at ht
  refine ht.congr_fun fun U => ?_
  by_cases hx : (fun i => integerParity (U i)) = X
  · rw [ite_eq_left hx, ite_eq_left (funext_iff.mp hx)]
  rw [ite_eq_right hx, ite_eq_right (mt funext hx)]

/-- Exact series for an arbitrary intersection of four interior count events
and one prescribed joint parity pattern. -/
theorem hasSum_joint_events (F : Fin 4 → (E → ℕ) → Prop) :
    HasSum (fun N => if jointSelection N = X ∧ ∀ i, F i (interiorCounts N i) then
        neutralCurrentMass (src s q) (dst d p) (coupling J c) N else 0)
      (((∏ u, Real.cosh (c u))^4 * jointWeight c X) *
        ∏ i, ∑' P, if F i P then sourceCurrentMass s d J (jointSource p q X i) P else 0) := by
  have hs (i : Fin 4) : Summable (fun P =>
      if F i P then sourceCurrentMass s d J (jointSource p q X i) P else 0) :=
    (hasSum_sourceCurrentMass s d J (jointSource p q X i)).summable.indicator {P | F i P}
  have hi := hasSum_prod_coordinates _ _ (fun i => (hs i).hasSum)
  let e := (Equiv.sumArrowEquivProdArrow (Fin 4 × E) (Fin 4 × I) ℕ).trans
    ((Equiv.curry (Fin 4) E ℕ).prodCongr (Equiv.curry (Fin 4) I ℕ)) |>.trans
    (Equiv.prodComm _ _)
  have ht := e.hasSum_iff.mpr (hasSum_real_pair (hasSum_jointCounts c X) hi)
  refine ht.congr_fun fun N => ?_
  symm
  change (if jointSelection N = X then ∏ i, ∏ u, c u ^ N (.inr (i,u)) /
    (N (.inr (i,u))).factorial else 0) *
      (∏ i, if F i (interiorCounts N i) then sourceCurrentMass s d J (jointSource p q X i)
        (interiorCounts N i) else 0) = _
  rw [Fintype.prod_ite_zero, ite_zero_mul_ite_zero, neutralCurrentMass_factor]
  by_cases hx : jointSelection N = X
  · rw [hx]
    split_ifs <;> rfl
  simp only [hx, false_and, ite_false]

/-- Summing all interior events leaves the product of four source normalizers. -/
theorem jointCurrentMass_eq :
    jointCurrentMass s d p q J c X =
      ((∏ u, Real.cosh (c u))^4 * jointWeight c X) *
        ∏ i, sourceCurrentZ s d J (jointSource p q X i) := by
  simpa only [jointCurrentMass, sourceCurrentZ, forall_const, and_true, ite_true] using
    (hasSum_joint_events s d p q J c X (fun _ _ => True)).tsum_eq

end TFIMCKG.FourTiles
