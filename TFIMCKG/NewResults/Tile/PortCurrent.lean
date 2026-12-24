module

public import TFIMCKG.NewResults.Tile.JointSource
public import TFIMCKG.NewResults.Tile.Pool
public import TFIMCKG.NewResults.Tile.Compare

/-!
# One port switch with integer multiplicities

Appendix J.6.3, p. 131, L5204–5209. Sum over two actual integer
currents, the first with the specified marks and the second with
no marks. The pooled support includes positive even multiplicities.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)
  (A B : V → SimonBit)

/-- The support projection of a pair with arbitrary prescribed boundaries. -/
theorem hasSum_sourceCurrentMass_pair (F : (E → Bool) → ℝ) :
    HasSum (fun N : (E → ℕ) × (E → ℕ) =>
      sourceCurrentMass s d J A N.1 * sourceCurrentMass s d J B N.2 *
        F (integerSupport (N.1 + N.2)))
      ((∏ e, Real.cosh (J e)) ^ 2 *
        ∑ P, ∑ R, sourceParityMass s d J A P * sourceParityMass s d J B R *
          ∑ ω, reserveWeight J ω * F (P ⊔ R ⊔ ω)) := by
  let G (P R U : E → Bool) :=
    if binaryIncidence s d (binaryBit ∘ P) = A ∧ binaryIncidence s d (binaryBit ∘ R) = B
    then F U else 0
  have hs := hasSum_product_fibers
    (fun e (n : ℕ × ℕ) =>
      J e ^ n.1 / n.1.factorial * (J e ^ n.2 / n.2.factorial))
    (fun e (b : Bool × Bool × Bool) =>
      (Real.cosh (J e) * (if b.1 then Real.tanh (J e) else 1)) *
      (Real.cosh (J e) * (if b.2.1 then Real.tanh (J e) else 1)) *
      (if b.2.2 then Real.tanh (J e) ^ 2 else 1 - Real.tanh (J e) ^ 2))
    (fun _ n => (decide (Odd n.1), decide (Odd n.2), decide (0 < n.1 + n.2)))
    (fun _ b => (b.1, b.2.1, b.1 ⊔ b.2.1 ⊔ b.2.2))
    (fun e t => hasSum_count_pair (J e) t)
    (fun t => G (fun e => (t e).1) (fun e => (t e).2.1) (fun e => (t e).2.2))
  let a := Equiv.arrowProdEquivProdArrow E (fun _ => ℕ) (fun _ => ℕ)
  have h := a.symm.hasSum_iff.mpr hs
  let b := Equiv.arrowProdEquivProdArrow E (fun _ => Bool) (fun _ => Bool × Bool)
  let c := Equiv.arrowProdEquivProdArrow E (fun _ => Bool) (fun _ => Bool)
  rw [← (b.trans ((Equiv.refl _).prodCongr c)).symm.sum_comp] at h
  have hm (c p r w z : ℝ) : c * p * (c * r) * w * z = c ^ 2 * (p * r * (w * z)) := by
    ring
  simp only [Fintype.sum_prod_type,prod_mul_distrib,hm,G,mul_ite_zero] at h
  simp only [sourceCurrentMass,sourceParityMass_eq,ite_zero_mul_ite_zero]
  simp only [mul_sum,ite_zero_mul,mul_ite_zero]
  exact h

/-- The unnormalized success sum has the two separated boundaries. -/
theorem hasSum_portCurrent_success :
    HasSum (fun N : (E → ℕ) × (E → ℕ) =>
      sourceCurrentMass s d J (A+B) N.1 * neutralCurrentMass s d J N.2 *
        (if AdmitsSource s d B (integerSupport (N.1 + N.2)) then (1:ℝ) else 0))
      (sourceCurrentZ s d J A * sourceCurrentZ s d J B) := by
  have h := hasSum_sourceCurrentMass_pair s d J 0 (A+B)
    (fun U => if AdmitsSource s d B U then 1 else 0)
  simp only [sourceCurrentMass_zero,sourceParityMass_zero] at h
  rw [sourceParityMass_switch] at h
  rw [sourceCurrentZ_eq_sourceSum,sourceCurrentZ_eq_sourceSum,mul_mul_mul_comm,
    ← pow_two,mul_comm (simonSourceSum _ _ _ A)]
  rw [← (Equiv.prodComm (E → ℕ) (E → ℕ)).hasSum_iff]
  simpa only [Function.comp_def,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,
    mul_comm _ (neutralCurrentMass s d J _),add_comm] using h

/-- Conditional success probability with the true factorial normalizers.
The two auxiliaries are spin insertions on the free tile. -/
theorem portCurrent_switch [Fintype V]
    (hAB : 0 < sourceCurrentZ s d J (A+B)) :
    (∑' N : (E → ℕ) × (E → ℕ),
      sourceCurrentMass s d J (A+B) N.1 * neutralCurrentMass s d J N.2 *
        (if AdmitsSource s d B (integerSupport (N.1 + N.2)) then (1:ℝ) else 0)) /
      (sourceCurrentZ s d J (A+B) * neutralCurrentZ s d J) =
      tileCorrelation s d J A * tileCorrelation s d J B / tileCorrelation s d J (A+B) := by
  have h₀ := (sum_cycleMass_pos s d J).trans_eq (sum_cycleMass_eq_source s d J)
  have h := (sourceCurrentZ_pos_iff s d J (A+B)).mp hAB
  have hp : 0 < ∏ e, Real.cosh (J e) := prod_pos fun _ _ => Real.cosh_pos _
  rw [(hasSum_portCurrent_success s d J A B).tsum_eq,← sourceCurrentZ_zero]
  simp only [sourceCurrentZ_eq_sourceSum,tileCorrelation]
  field_simp

end TFIMCKG
