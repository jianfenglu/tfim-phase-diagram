module
public import TFIMCKG.TransportTelescope

/-! Exact time-ordered product and the telescoping comparison in
the proof of Proposition 5.5. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

section Algebra
variable {A : Type*} [Ring A]

def transportFilterProduct (P : ℕ → A) : ℕ → A
  | 0 => 1
  | n+1 => transportFilterProduct P n * P n

def transportFilterSuffix (P : ℕ → A) (k : ℕ) : ℕ → A
  | 0 => 1
  | n+1 => if k < n then transportFilterSuffix P k n * P n else 1

theorem transportFilterProduct_conjugates [StarRing A] (S : A) (P : ℕ → A)
    (hP : ∀ j, star (P j) = P j) (j : ℕ) :
    purificationTransportIterate S P j =
      star (transportFilterProduct P j) * S * transportFilterProduct P j := by
  induction j with
  | zero => simp [purificationTransportIterate,transportFilterProduct]
  | succ j ih =>
    simp only [purificationTransportIterate,transportFilterProduct,star_mul,hP,ih,mul_assoc]

theorem transportFilterProduct_sub_one (P : ℕ → A) (j : ℕ) :
    transportFilterProduct P j - 1 =
      ∑ k ∈ Finset.range j, (P k - 1) * transportFilterSuffix P k j := by
  induction j with
  | zero => simp [transportFilterProduct]
  | succ j ih =>
    simp only [transportFilterProduct,Finset.sum_range_succ]
    have hs : ∑ k ∈ Finset.range j, (P k - 1) * transportFilterSuffix P k (j+1) =
        (∑ k ∈ Finset.range j, (P k - 1) * transportFilterSuffix P k j) * P j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [transportFilterSuffix,ite_eq_left (Finset.mem_range.mp hk),mul_assoc]
    rw [hs,←ih,transportFilterSuffix,ite_eq_right (lt_irrefl j),mul_one]
    noncomm_ring

theorem transportFilterProduct_sub_last (P : ℕ → A) (j : ℕ) :
    transportFilterProduct P (j+1) - P j =
      ∑ k ∈ Finset.range j, (P k - 1) * transportFilterSuffix P k (j+1) := by
  rw [transportFilterProduct]
  calc
    _ = (transportFilterProduct P j - 1) * P j := by rw [sub_mul,one_mul]
    _ = _ := by
      rw [transportFilterProduct_sub_one, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [transportFilterSuffix,ite_eq_left (Finset.mem_range.mp hk),mul_assoc]

end Algebra

section Norm
variable {A : Type*} [NormedRing A] [NormOneClass A] [StarRing A] [NormedStarGroup A]

omit [StarRing A] [NormedStarGroup A] in
theorem transportFilterProduct_norm (P : ℕ → A) (hP : ∀ j, ‖P j‖ ≤ 1) (j : ℕ) :
    ‖transportFilterProduct P j‖ ≤ 1 := by
  induction j with
  | zero => simp [transportFilterProduct]
  | succ j ih =>
    rw [transportFilterProduct]
    exact (norm_mul_le _ _).trans (by
      simpa using mul_le_mul ih (hP j) (norm_nonneg _) (show (0:ℝ)≤1 by norm_num))

/-- Basis-free estimate of the error between the full motion and the last
filter alone. The local spectral input can be supplied as a bound on each
ordered suffix, without commuting distinct regional filters. -/
theorem purificationTransport_iterate_bound (S : A) (P : ℕ → A)
    (hstar : ∀ k, star (P k) = P k) (hP : ∀ k, ‖P k‖ ≤ 1)
    (j : ℕ) (e : ℕ → ℝ)
    (he : ∀ k < j, ‖(P k - 1) * transportFilterSuffix P k (j+1)‖ ≤ e k) :
    ‖purificationTransportIterate S P (j+1)‖ ≤
      ‖P j * S * P j‖ + 2 * ‖S‖ * ∑ k ∈ Finset.range j, e k := by
  let R := transportFilterProduct P (j+1)
  let Q := P j
  have hR : ‖R‖ ≤ 1 := transportFilterProduct_norm P hP _
  have hQ : ‖Q‖ ≤ 1 := hP j
  have hdiff : ‖R-Q‖ ≤ ∑ k ∈ Finset.range j, e k := by
    dsimp only [R,Q]
    rw [transportFilterProduct_sub_last P j]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => he k (Finset.mem_range.mp hk))
  have hy : (star R * S * R) - (star Q * S * Q) =
      (star R - star Q) * S * R + star Q * S * (R-Q) := by
    noncomm_ring
  have hT : ‖star R * S * R - star Q * S * Q‖ ≤ 2*‖S‖*‖R-Q‖ := by
    rw [hy]
    have hsR : ‖(star R - star Q) * S * R‖ ≤ ‖R-Q‖ * ‖S‖ := by
      calc
        _ ≤ (‖star R - star Q‖ * ‖S‖) * ‖R‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ _ := by
          have heq : ‖star R - star Q‖ = ‖R-Q‖ := by rw [←star_sub,norm_star]
          rw [heq]
          exact mul_le_of_le_one_right (by positivity) hR
    have hsQ : ‖star Q * S * (R-Q)‖ ≤ ‖S‖ * ‖R-Q‖ := by
      calc
        _ ≤ (‖star Q‖ * ‖S‖) * ‖R-Q‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ _ := by
          rw [norm_star]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (norm_nonneg _) hQ) (norm_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add hsR hsQ).trans_eq (by ring))
  rw [transportFilterProduct_conjugates S P hstar]
  change ‖star R*S*R‖ ≤ ‖Q*S*Q‖ + _
  calc
    _ ≤ ‖star R*S*R-star Q*S*Q‖ + ‖star Q*S*Q‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by
      have hQstar : star Q = Q := hstar j
      rw [hQstar] at hT ⊢
      linarith [hT,mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2 * ‖S‖ by positivity)]

end Norm
end TFIMCKG
