module
public import TFIMCKG.OrderedAnnulusForestCount

/-! First-moment contraction of the excess active-cluster count.
The successes may be dependent or use overlapping patches. A
conditional lower bound for each success suffices after the
deterministic forest count. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedAnnulus_success_linear_drift {Ω I : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z)
    (k : ℕ) (next : Ω → ℕ) (T : Finset I) (hT : T.card = k-1)
    (B : I → Ω → Prop) (p : ℝ)
    (hMass : ∀ i ∈ T, p*(∑ z, w z) ≤ ∑ z, if B i z then w z else 0)
    (hContraction : ∀ z, next z ≤ k-(T.filter fun i => B i z).card) :
    ∑ z, w z*((next z-1:ℕ):ℝ) ≤
      (1-p)*((k-1:ℕ):ℝ)*(∑ z, w z) := by
  let N z := (T.filter fun i => B i z).card
  have hCard (z) : N z ≤ k-1 := by
    rw [← hT]
    exact Finset.card_filter_le _ _
  have hPoint (z) : ((next z-1:ℕ):ℝ) + (N z:ℝ) ≤ ((k-1:ℕ):ℝ) := by
    have h := orderedAnnulus_excess_drop k (next z) (N z) (hContraction z) (hCard z)
    have hb : next z ≤ k := (hContraction z).trans (Nat.sub_le _ _)
    have h' : (next z-1)+(N z) ≤ k-1 := by omega
    exact_mod_cast h'
  have hWeighted := Finset.sum_le_sum (s := (Finset.univ : Finset Ω))
    (fun z _ => mul_le_mul_of_nonneg_left (hPoint z) (hw z))
  rw [← Finset.sum_mul] at hWeighted
  simp_rw [mul_add,Finset.sum_add_distrib] at hWeighted
  have hCount (z) : (N z:ℝ) = ∑ i ∈ T, if B i z then (1:ℝ) else 0 := by
    unfold N
    rw [← Finset.sum_filter]
    simp
  have hTotal : p*((k-1:ℕ):ℝ)*(∑ z, w z) ≤ ∑ z, w z*(N z:ℝ) := by
    simp_rw [hCount,Finset.mul_sum]
    rw [Finset.sum_comm]
    have h := Finset.sum_le_sum (s := T) (fun i hi => hMass i hi)
    rw [Finset.sum_const,nsmul_eq_mul,hT] at h
    have hS (i : I) : (∑ z, if B i z then w z else 0) =
        ∑ z, w z*(if B i z then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : B i z <;> simp [hz]
    simp_rw [hS] at h
    rw [← Finset.mul_sum]
    exact (show p*((k-1:ℕ):ℝ)*(∑ z,w z) =
        ((k-1:ℕ):ℝ)*(p*(∑ z,w z)) by ring).le.trans h
  nlinarith only [hWeighted,hTotal]

end TFIMCKG
