module

public import TFIMCKG.NewResults.Integer.Law

/-!
# The two-current parity and support law

Appendix I.6.1, p. 115, L4755 and Appendix J.9.1, p. 138, L5363–5367.
Retain both parity graphs and the support of the full pooled integer
current. This gives the observable space needed for the signs and
component tests in Appendix J.9.5, pp. 141–142, L5420–5432.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

private theorem sum_three_bits (f : (E → Bool × Bool × Bool) → ℝ) :
    (∑ t, f t) = ∑ P : E → Bool, ∑ R : E → Bool, ∑ ω : E → Bool,
      f (fun e => (P e, R e, ω e)) := by
  let b := Equiv.arrowProdEquivProdArrow E (fun _ => Bool) (fun _ => Bool × Bool)
  let c := Equiv.arrowProdEquivProdArrow E (fun _ => Bool) (fun _ => Bool)
  rw [← (b.trans ((Equiv.refl _).prodCongr c)).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem hasSum_integer_pair_unrestricted
    (F : (E → Bool) → (E → Bool) → (E → Bool) → ℝ) :
    HasSum (fun N : (E → ℕ) × (E → ℕ) =>
      (∏ e, J e ^ N.1 e / (N.1 e).factorial) * (∏ e, J e ^ N.2 e / (N.2 e).factorial) *
        F (integerParity N.1) (integerParity N.2) (integerSupport (N.1 + N.2)))
      ((∏ e, Real.cosh (J e)) ^ 2 *
        ∑ P : E → Bool, ∑ R : E → Bool,
          (∏ e, if P e then Real.tanh (J e) else 1) *
          (∏ e, if R e then Real.tanh (J e) else 1) *
          ∑ ω, reserveWeight J ω * F P R (P ⊔ R ⊔ ω)) := by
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
    (fun t => F (fun e => (t e).1) (fun e => (t e).2.1) (fun e => (t e).2.2))
  let a := Equiv.arrowProdEquivProdArrow E (fun _ => ℕ) (fun _ => ℕ)
  have h := a.symm.hasSum_iff.mpr hs
  rw [sum_three_bits] at h
  have hm (c p r w z : ℝ) : c * p * (c * r) * w * z = c ^ 2 * (p * r * (w * z)) := by
    ring
  simp only [Finset.prod_mul_distrib, hm] at h
  simp only [Finset.mul_sum]
  exact h

/-- Two independent neutral currents have the same parity and pooled support
law as two cycles augmented by the independent even reserve. The identity
retains all factorial weights and holds for signed tests. -/
theorem hasSum_neutralCurrentMass_pair
    (F : (E → Bool) → (E → Bool) → (E → Bool) → ℝ) :
    HasSum (fun N : (E → ℕ) × (E → ℕ) =>
      neutralCurrentMass s d J N.1 * neutralCurrentMass s d J N.2 *
        F (integerParity N.1) (integerParity N.2) (integerSupport (N.1 + N.2)))
      ((∏ e, Real.cosh (J e)) ^ 2 *
        ∑ P, ∑ R, cycleMass s d J P * cycleMass s d J R *
          ∑ ω, reserveWeight J ω * F P R (P ⊔ R ⊔ ω)) := by
  have h := hasSum_integer_pair_unrestricted J (fun P R U =>
    if binaryIncidence s d (binaryBit ∘ P) = 0 ∧ binaryIncidence s d (binaryBit ∘ R) = 0
    then F P R U else 0)
  simp only [neutralCurrentMass, cycleMass_eq, ite_zero_mul_ite_zero]
  simp only [ite_zero_mul, mul_ite_zero, Finset.sum_ite_irrel, Finset.sum_const_zero] at h ⊢
  exact h

end TFIMCKG
