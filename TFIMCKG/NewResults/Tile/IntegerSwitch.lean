module

public import TFIMCKG.NewResults.Tile.Block
public import TFIMCKG.NewResults.Seams.IntegerPair
public import TFIMCKG.NewResults.Integer.Normalize

/-!
# Four simultaneous switches on the actual integer currents

Appendix J.6.3, L5204–5211. The second current lives on four
isolated tiles. Its joint couplings vanish. The event is tested on
the pooled interior occurrences using the outgoing marks of the
first current only. The full sum includes every joint count.
-/

public noncomputable section
namespace TFIMCKG
namespace FourTiles
open Finset
open scoped Classical

variable {V E I : Type} [Fintype E] [Fintype I] (s d : E → V)
  (p q : I → V) (J : E → ℝ) (c : I → ℝ)

-- One donor on the graph with all joints deleted is four isolated donors.
private theorem sum_cycleMass_zero_joint (F : (Fin 4 → E → Bool) → ℝ) :
    (∑ R, cycleMass (src s q) (dst d p) (coupling J 0) R * F (inside R)) =
      ∑ D, (∏ i, cycleMass s d J (D i)) * F D := by
  rw [← FourTiles.join.sum_comp, Fintype.sum_prod_type]
  let Z : Fin 4 → I → Bool := fun _ _ => false
  rw [sum_eq_single_of_mem Z (mem_univ Z)]
  · refine sum_congr rfl fun D _ => ?_
    have h₀ (i : Fin 4) : jointSource p q Z i = 0 := by
      have hz : binaryBit ∘ (fun _ : I => false) = 0 := rfl
      simp only [jointSource, incoming, outgoing, Z, hz, map_zero, add_zero]
    have hz : jointWeight 0 Z = 1 := by simp [jointWeight, simonWeight, simonLocalWeight, Z]
    simp only [cycleMass_join, h₀, hz, one_mul, sourceParityMass_zero]
    rfl
  intro X _ hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hi
  have hx : X i u = true := Bool.eq_true_of_not_eq_false hu
  have he : jointWeight 0 X = 0 := by
    refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ u) ?_)
    simp [simonLocalWeight, hx]
  simp only [cycleMass_join, he, zero_mul, sum_const_zero]

private theorem sum_inside_reserveWeight (F : (Fin 4 → E → Bool) → ℝ) :
    (∑ R, reserveWeight (coupling J c) R * F (inside R)) =
      ∑ W, (∏ i, reserveWeight J (W i)) * F W := by
  rw [← FourTiles.join.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun W _ => ?_
  have he (X : Fin 4 → I → Bool) : reserveWeight (coupling J c) (FourTiles.join (X,W)) =
      (∏ i, reserveWeight J (W i)) * ∏ i, reserveWeight c (X i) := by
    simp only [reserveWeight, Fintype.prod_sum_type, Fintype.prod_prod_type,
      coupling, FourTiles.join, Equiv.coe_fn_mk]
    rfl
  change (∑ X, reserveWeight (coupling J c) (FourTiles.join (X,W)) * F W) = _
  simp only [he, ← sum_mul, ← mul_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin 4) x => reserveWeight c x)]
  simp only [sum_reserveWeight, prod_const_one, mul_one]

-- Recover the joint-averaged test on actual integer counts. This test uses
-- only the first current's outgoing marks and the pooled interior support.
theorem integer_switch [Fintype V] :
    let S := src s q
    let D := dst d p
    let H := coupling J c
    let H₀ := coupling J (0 : I → ℝ)
    (∑' N : (FourEdges E I → ℕ) × (FourEdges E I → ℕ),
      neutralCurrentMass S D H N.1 * neutralCurrentMass S D H₀ N.2 *
        (∏ i, if AdmitsSource s d (outgoing q (FourTiles.join.symm (integerParity N.1)).1 i)
          (inside (integerSupport (N.1 + N.2)) i) then (1:ℝ) else 0)) /
      (neutralCurrentZ S D H * neutralCurrentZ S D H₀) =
    separated s d p q J c / total s d p q J c := by
  intro S D H H₀
  let B : Set (FourEdges E I) := {e | e.isRight}
  let f (X : Fin 4 → I → Bool) (i : Fin 4) (U : E → Bool) :=
    if AdmitsSource s d (outgoing q X i) U then (1:ℝ) else 0
  let F (Q _R U : FourEdges E I → Bool) := ∏ i, f (FourTiles.join.symm Q).1 i (inside U i)
  have hB : (fun e => if e ∈ B then 0 else H e) = H₀ := by
    funext e
    rcases e with ⟨i,e⟩ | ⟨i,u⟩ <;> simp [B,H,H₀,coupling]
  have hF (Q R U : FourEdges E I → Bool) :
      F Q R (fun e => decide (e ∈ B) || U e) = F Q R U := by
    have he : inside (fun e => decide (e ∈ B) || U e) = inside U := by
      funext i e
      simp [B,inside]
    simp only [F, he]
  have h := (hasSum_neutralCurrentMass_pair_deleted S D H B F).tsum_eq
  simp only [hF, fun e => congrFun hB e] at h
  change (∑' N : (FourEdges E I → ℕ) × (FourEdges E I → ℕ),
    neutralCurrentMass S D H N.1 * neutralCurrentMass S D H₀ N.2 *
      F (integerParity N.1) (integerParity N.2) (integerSupport (N.1 + N.2))) / _ = _
  have eu := Subsingleton.elim (fun x y : FourEdges E I => Classical.propDecidable (x = y))
    (inferInstance : DecidableEq (FourEdges E I))
  rw [h, neutralCurrentZ_eq_sum_cycleMass, neutralCurrentZ_eq_sum_cycleMass]
  rw [eu]
  rw [mul_mul_mul_comm (∏ e, Real.cosh (H e)) (∑ P, cycleMass S D H P),
    mul_div_mul_left _ _ (mul_ne_zero (prod_pos fun _ _ => Real.cosh_pos _).ne'
      (prod_pos fun _ _ => Real.cosh_pos _).ne')]
  have hd : (∑ R, cycleMass S D H₀ R) = (simonSourceSum s d (Real.tanh ∘ J) 0)^4 := by
    have hr := sum_cycleMass_zero_joint s d p q J (fun _ => 1)
    simp only [mul_one] at hr
    rw [← Fintype.prod_sum (fun (_ : Fin 4) x => cycleMass s d J x)] at hr
    simpa only [sum_cycleMass_eq_source s d J, prod_const, card_univ,
      Fintype.card_fin] using hr
  rw [hd, ← mul_div_mul_right (separated s d p q J c) (total s d p q J c)
    (pow_ne_zero 4 (neutral_pos s d (J := J)).ne')]
  refine congrArg (· / _) ?_
  rw [← FourTiles.join.sum_comp, Fintype.sum_prod_type, separated, sum_mul]
  refine sum_congr rfl fun X _ => ?_
  let m (i : Fin 4) (P : E → Bool) := sourceParityMass s d J (jointSource p q X i) P
  let r (i : Fin 4) (P R : E → Bool) := ∑ W, reserveWeight J W * f X i (P ⊔ R ⊔ W)
  have hf (i : Fin 4) : splitWeight s d p q J X i * simonSourceSum s d (Real.tanh ∘ J) 0 =
      ∑ P, m i P * (∑ R, cycleMass s d J R * r i P R) := by
    simp only [mul_sum, ← mul_assoc, mul_comm _ (cycleMass s d J _)]
    rw [sum_comm, splitWeight, div_mul_cancel₀ _ (neutral_pos s d (J := J)).ne',
      ← sourceParityMass_switch]
    refine sum_congr rfl fun R _ => sum_congr rfl fun P _ => ?_
    rw [sup_comm R P]
    rfl
  have he : (∏ i, splitWeight s d p q J X i) * simonSourceSum s d (Real.tanh ∘ J) 0 ^ 4 =
      ∏ i, ∑ P, m i P * (∑ R, cycleMass s d J R * r i P R) := by
    simp only [← hf, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [mul_assoc, he, Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  have hw (R : FourEdges E I → Bool) :
      (∑ W, reserveWeight H W * F (FourTiles.join (X,P)) R (FourTiles.join (X,P) ⊔ R ⊔ W)) =
        ∏ i, r i (P i) (inside R i) := by
    refine (sum_inside_reserveWeight J c
      (fun W => ∏ i, f X i (P i ⊔ inside R i ⊔ W i))).trans ?_
    simp only [r, Fintype.prod_sum, prod_mul_distrib]
  simp only [hw, mul_assoc, ← mul_sum]
  rw [sum_cycleMass_zero_joint s d p q J (fun R => ∏ i, r i (P i) (R i))]
  simp only [S, D, H, cycleMass_join, prod_mul_distrib, Fintype.prod_sum, m, mul_assoc]

-- The product used in the preceding numerator is the exact component test.
theorem switch_test_eq [Fintype V] (X : Fin 4 → I → Bool) (U : Fin 4 → E → Bool) :
    (∏ i, if AdmitsSource s d (outgoing q X i) (U i) then (1:ℝ) else 0) =
      if ∀ i, ∀ k : OddPart s d (U i),
        (∑ v with oddPart s d (U i) v = k, outgoing q X i v) = 0 then 1 else 0 := by
  simp only [Fintype.prod_ite_zero, prod_const_one, AdmitsSource, exists_binaryIncidence_le_iff]

end FourTiles
end TFIMCKG
