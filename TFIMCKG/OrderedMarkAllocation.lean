module

public import TFIMCKG.OrderedPoissonSplitting
public import Mathlib.Algebra.MvPolynomial.Coeff

/-! Counting iid mark allocations into finitely many cells. The
multinomial coefficient is recovered from the exact coefficient of a
multivariate polynomial, rather than postulated as a sampling law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {I : Type*} [Fintype I]

def markAllocationExponent (n : ℕ) (a : Fin n → I) : I →₀ ℕ :=
  ∑ i, Finsupp.single (a i) 1

def markAllocationCounts (n : ℕ) (a : Fin n → I) (i : I) : ℕ :=
  (Finset.univ.filter fun j : Fin n => a j = i).card

omit [Fintype I] in
theorem markAllocationExponent_eq_counts (n : ℕ) (a : Fin n → I) (i : I) :
    markAllocationExponent n a i = markAllocationCounts n a i := by
  unfold markAllocationExponent markAllocationCounts
  rw [Finsupp.finsetSum_apply]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp [Finsupp.single_apply,eq_comm]

/-- Exact number of tuples with prescribed cell multiplicities. -/
theorem markAllocation_card (n : ℕ) (d : I → ℕ) (hd : ∑ i, d i = n) :
    (Finset.univ.filter fun a : Fin n → I => markAllocationCounts n a = d).card =
      Nat.multinomial (Finset.univ : Finset I) d := by
  classical
  let d' : I →₀ ℕ := Finsupp.equivFunOnFinite.symm d
  let X : I → MvPolynomial I ℕ := MvPolynomial.X
  have hpoly : (∑ i, X i)^n = ∑ a : Fin n → I, ∏ j : Fin n, X (a j) := by
    have h := (Finset.sum_prod_piFinset (Finset.univ : Finset I) (fun _ : Fin n => X))
    simpa only [Fintype.piFinset_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h.symm
  have hProd (a : Fin n → I) : (∏ j : Fin n, X (a j)) =
      MvPolynomial.monomial (markAllocationExponent n a) (1:ℕ) := by
    unfold markAllocationExponent X MvPolynomial.X
    simpa using
      (MvPolynomial.monomial_sum_prod (Finset.univ : Finset (Fin n))
        (fun j => Finsupp.single (a j) 1) (fun _ => (1:ℕ))).symm
  have h1 := congrArg (fun Q : MvPolynomial I ℕ => Q.coeff d') hpoly
  change ((∑ i, MvPolynomial.X i : MvPolynomial I ℕ)^n).coeff d' =
    (∑ a : Fin n → I, ∏ j : Fin n, X (a j)).coeff d' at h1
  rw [MvPolynomial.coeff_sum_X_pow_of_fintype,MvPolynomial.coeff_sum] at h1
  have hd' : d'.sum (fun _ q => q) = n := by
    rw [Finsupp.sum_fintype]
    exact hd
    intro i
    rfl
  rw [ite_eq_left hd'] at h1
  simp_rw [hProd,MvPolynomial.coeff_monomial] at h1
  have h' (a : Fin n → I) : markAllocationExponent n a = d' ↔ markAllocationCounts n a = d := by
    constructor
    · intro e
      funext i
      rw [← markAllocationExponent_eq_counts,e]
      rfl
    · intro e
      ext i
      rw [markAllocationExponent_eq_counts,e]
      rfl
  simp_rw [h'] at h1
  rw [← Finset.card_filter] at h1
  rw [← h1]
  exact Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)

end TFIMCKG
