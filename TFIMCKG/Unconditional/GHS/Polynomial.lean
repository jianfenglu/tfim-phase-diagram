module

public import TFIMCKG.Unconditional.GHS.Site
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Nonnegative coefficients in the four transformed spins

A product of site monomials has nonnegative total sum by factorization.
The same holds after multiplying a polynomial with nonnegative coefficients
by the exponential of another such polynomial, by the real exponential
series. No pointwise sign condition on either polynomial is needed.
-/

@[expose] public noncomputable section
namespace TFIMCKG.GHS

/-- A single monomial in the four transformed spins at one site. -/
def SiteMonomial (f : Quad → ℝ) : Prop :=
  ∃ a b c d : ℕ, ∀ p, f p = A p ^ a * B p ^ b * C p ^ c * D p ^ d

private theorem SiteMonomial.one : SiteMonomial (fun _ => 1) :=
  ⟨0, 0, 0, 0, by simp⟩

private theorem SiteMonomial.mul {f g : Quad → ℝ} (hf : SiteMonomial f)
    (hg : SiteMonomial g) : SiteMonomial (fun p => f p * g p) := by
  obtain ⟨a,b,c,d,he⟩ := hf
  obtain ⟨i,j,k,l,hk⟩ := hg
  refine ⟨a+i,b+j,c+k,d+l,fun p => ?_⟩
  simp only [he,hk]
  ring

private theorem SiteMonomial.sum_nonneg {f : Quad → ℝ} (hf : SiteMonomial f) :
    0 ≤ ∑ p, f p := by
  obtain ⟨a,b,c,d,he⟩ := hf
  simp_rw [he]
  exact sum_monomial_nonneg a b c d

variable {V : Type} [Fintype V]

/-- Functions expressible as nonnegative linear combinations of products of
single-site monomials. Sites may occur with arbitrary multiplicities. -/
inductive PositivePoly : ((V → Quad) → ℝ) → Prop
  | prod (t : V → Quad → ℝ) (ht : ∀ x, SiteMonomial (t x)) :
      PositivePoly (fun s => ∏ x, t x (s x))
  | add {f g} (hf : PositivePoly f) (hg : PositivePoly g) :
      PositivePoly (fun s => f s + g s)
  | scale {c : ℝ} {f} (hc : 0 ≤ c) (hf : PositivePoly f) :
      PositivePoly (fun s => c * f s)

namespace PositivePoly

variable {f g : (V → Quad) → ℝ}

private theorem one : PositivePoly (V := V) (fun _ => 1) := by
  simpa using (prod (V := V) (fun _ _ => 1) (fun _ => SiteMonomial.one))

private theorem zero : PositivePoly (V := V) (fun _ => 0) := by
  simpa using scale (le_refl (0 : ℝ)) (one (V := V))

private theorem site (x : V) {t : Quad → ℝ} (ht : SiteMonomial t) :
    PositivePoly (fun s => t (s x)) := by
  classical
  have h (y : V) : SiteMonomial (fun p => if y = x then t p else 1) := by
    by_cases he : y = x
    · simpa [he] using ht
    · simpa [he] using SiteMonomial.one
  simpa only [Fintype.prod_ite_eq'] using prod (fun y p => if y = x then t p else 1) h

theorem siteA (x : V) : PositivePoly (fun s => A (s x)) :=
  site x ⟨1,0,0,0,by simp⟩

theorem siteB (x : V) : PositivePoly (fun s => B (s x)) :=
  site x ⟨0,1,0,0,by simp⟩

theorem siteC (x : V) : PositivePoly (fun s => C (s x)) :=
  site x ⟨0,0,1,0,by simp⟩

theorem siteD (x : V) : PositivePoly (fun s => D (s x)) :=
  site x ⟨0,0,0,1,by simp⟩

theorem mul (hf : PositivePoly f) (hg : PositivePoly g) :
    PositivePoly (fun s => f s * g s) := by
  induction hf with
  | prod t ht =>
    induction hg with
    | prod u hu =>
      simp_rw [← Finset.prod_mul_distrib]
      exact prod (fun x p => t x p * u x p) (fun x => (ht x).mul (hu x))
    | add _ _ ih ik =>
      simp_rw [mul_add]
      exact ih.add ik
    | scale hc _ ih =>
      convert scale hc ih using 1
      ext s
      ring
  | add _ _ ih ik =>
    simp_rw [add_mul]
    exact ih.add ik
  | scale hc _ ih =>
    simp_rw [mul_assoc]
    exact scale hc ih

theorem sum {I : Type} [Fintype I] {F : I → (V → Quad) → ℝ}
    (hF : ∀ i, PositivePoly (F i)) : PositivePoly (fun s => ∑ i, F i s) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using (zero (V := V))
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i).add ih

private theorem pow (hf : PositivePoly f) (n : ℕ) :
    PositivePoly (fun s => f s ^ n) := by
  induction n with
  | zero => simpa using (one (V := V))
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

variable [DecidableEq V]

private theorem sum_nonneg (hf : PositivePoly f) : 0 ≤ ∑ s, f s := by
  induction hf with
  | prod t ht =>
    rw [← Fintype.prod_sum t]
    exact Finset.prod_nonneg fun x _ => (ht x).sum_nonneg
  | add _ _ ih ik =>
    rw [Finset.sum_add_distrib]
    exact add_nonneg ih ik
  | scale hc _ ih =>
    rw [← Finset.mul_sum]
    exact mul_nonneg hc ih

/-- Tilting by the exponential preserves the sign of the total sum. -/
theorem exp_mul_sum_nonneg (hf : PositivePoly f) (hg : PositivePoly g) :
    0 ≤ ∑ s, Real.exp (f s) * g s := by
  have hs (s : V → Quad) : HasSum (fun n : ℕ => f s ^ n / n.factorial * g s)
      (Real.exp (f s) * g s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (f s)).mul_right _
  refine hasSum_le (fun n => ?_) hasSum_zero
    (hasSum_sum (s := Finset.univ) (fun s _ => hs s))
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_nonneg (((hf.pow n).mul hg).sum_nonneg) (Nat.cast_nonneg _)

end PositivePoly
end TFIMCKG.GHS
