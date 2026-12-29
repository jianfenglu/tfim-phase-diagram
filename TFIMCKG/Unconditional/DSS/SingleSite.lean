module
public import TFIMCKG.Unconditional.DSS.Induction

/-! # Finite Ising single-site comparison

Ding–Song–Sun, *A new correlation inequality for Ising models with external
fields*, Theorem 1.1, specialized to a single positive field increment.
All signed background fields remain finite and arbitrary. -/

@[expose] public noncomputable section
namespace TFIMCKG
open FiniteDSS

/-- The standard simple-graph DSS input, with no literature premises. -/
theorem finiteIsingDSS : DisorderedStandardFiniteDSSSingleSite := by
  intro V _ _ _ A hs hd hn g x y t ht
  let h := disorderedDSSFieldToggle (0 : V → ℝ) y t
  have hh (i : V) : 0 ≤ h i := by
    simp only [h, disorderedDSSFieldToggle, Pi.zero_apply, zero_add]
    exact ite_nonneg ht.le le_rfl
  have he₁ : disorderedDSSFieldToggle g y t = h + g := by
    funext i
    simp [h, disorderedDSSFieldToggle, add_comm]
  have he₂ : disorderedDSSFieldToggle g y (-t) = -(h - g) := by
    funext i
    by_cases hi : i = y <;> simp [h, disorderedDSSFieldToggle, hi, sub_eq_add_neg]
  have he₃ : disorderedDSSFieldToggle (0 : V → ℝ) y (-t) = -h := by
    funext i
    by_cases hi : i = y <;> simp [h, disorderedDSSFieldToggle, hi]
  change mag A (disorderedDSSFieldToggle g y t) x - mag A (disorderedDSSFieldToggle g y (-t)) x ≤
    mag A h x - mag A (disorderedDSSFieldToggle 0 y (-t)) x
  rw [he₁, he₂, he₃, mag_neg, mag_neg, sub_neg_eq_add, sub_neg_eq_add, ← two_mul]
  exact (centered A hs hd hn h hh g x).2

end TFIMCKG
