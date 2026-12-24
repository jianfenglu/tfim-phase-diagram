module
public import TFIMCKG.TransportTelescope

/-! Finite norm-stable cut approximations to the ordered transport. The
bounds are linear in the number of filters and contain no ordering loss. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

section Norm
variable {A : Type*} [NormedRing A]

theorem exterior_transport_iterate_norm_le (T : A) (Q : ℕ→A)
    (hQ : ∀ j,‖Q j‖≤1) (n : ℕ) :
    ‖purificationTransportIterate T Q n‖≤‖T‖ := by
  induction n with
  | zero => simp [purificationTransportIterate]
  | succ n ih =>
    rw [purificationTransportIterate]
    calc
      _ ≤ (‖Q n‖*‖purificationTransportIterate T Q n‖)*‖Q n‖ :=
        (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
      _ ≤ (1*‖T‖)*1 := by gcongr <;> exact hQ n
      _ = _ := by ring

theorem exterior_transport_iterate_cut_error (S T : A) (P Q : ℕ→A)
    (hP : ∀ j,‖P j‖≤1) (hQ : ∀ j,‖Q j‖≤1) (n : ℕ) :
    ‖purificationTransportIterate S P n-purificationTransportIterate T Q n‖≤
      ‖S-T‖+2*‖T‖*∑ j∈Finset.range n,‖P j-Q j‖ := by
  induction n with
  | zero => simp [purificationTransportIterate]
  | succ n ih =>
    let U := purificationTransportIterate S P n
    let V := purificationTransportIterate T Q n
    have hV : ‖V‖≤‖T‖ := exterior_transport_iterate_norm_le T Q hQ n
    rw [purificationTransportIterate,purificationTransportIterate,Finset.sum_range_succ]
    change ‖P n*U*P n-Q n*V*Q n‖≤_
    have he : P n*U*P n-Q n*V*Q n=
        P n*(U-V)*P n+((P n-Q n)*V*P n+Q n*V*(P n-Q n)) := by noncomm_ring
    rw [he]
    have h₁ : ‖P n*(U-V)*P n‖≤‖U-V‖ := by
      calc
        _ ≤ (‖P n‖*‖U-V‖)*‖P n‖ :=
          (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
        _ ≤ (1*‖U-V‖)*1 := by gcongr <;> exact hP n
        _ = _ := by ring
    have h₂ : ‖(P n-Q n)*V*P n‖≤‖P n-Q n‖*‖T‖ := by
      calc
        _ ≤ (‖P n-Q n‖*‖V‖)*‖P n‖ :=
          (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
        _ ≤ (‖P n-Q n‖*‖T‖)*1 := by gcongr; exact hP n
        _ = _ := by ring
    have h₃ : ‖Q n*V*(P n-Q n)‖≤‖T‖*‖P n-Q n‖ := by
      calc
        _ ≤ (‖Q n‖*‖V‖)*‖P n-Q n‖ :=
          (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
        _ ≤ (1*‖T‖)*‖P n-Q n‖ := by gcongr; exact hQ n
        _ = _ := by ring
    apply (norm_add_le _ _).trans
    apply (add_le_add h₁ ((norm_add_le _ _).trans (add_le_add h₂ h₃))).trans
    change ‖U-V‖ ≤ _ at ih
    linarith only [ih]

theorem exterior_transport_commutator_cut_error (S T : A) (P Q : ℕ→A)
    (hP : ∀ j,‖P j‖≤1) (hQ : ∀ j,‖Q j‖≤1) (n : ℕ) :
    ‖purificationTransportTerm S P n-purificationTransportTerm T Q n‖≤
      2*‖S-T‖+4*‖T‖*∑ j∈Finset.range (n+1),‖P j-Q j‖ := by
  let U := purificationTransportIterate S P n
  let V := purificationTransportIterate T Q n
  have hV : ‖V‖≤‖T‖ := exterior_transport_iterate_norm_le T Q hQ n
  unfold purificationTransportTerm
  change ‖U*P n-P n*U-(V*Q n-Q n*V)‖≤_
  rw [show U*P n-P n*U-(V*Q n-Q n*V)=
    ((U-V)*P n+V*(P n-Q n))-(P n*(U-V)+(P n-Q n)*V) by noncomm_ring]
  have h₁ : ‖(U-V)*P n‖≤‖U-V‖ :=
    (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (hP n))
  have h₂ : ‖V*(P n-Q n)‖≤‖T‖*‖P n-Q n‖ :=
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
  have h₃ : ‖P n*(U-V)‖≤‖U-V‖ :=
    (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (hP n))
  have h₄ : ‖(P n-Q n)*V‖≤‖P n-Q n‖*‖T‖ :=
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))
  have h := exterior_transport_iterate_cut_error S T P Q hP hQ n
  change ‖U-V‖ ≤ _ at h
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    ((norm_add_le _ _).trans (add_le_add h₃ h₄))).trans
  rw [Finset.sum_range_succ]
  nlinarith only [h,mul_nonneg (norm_nonneg (P n-Q n)) (norm_nonneg T)]

end Norm
end TFIMCKG
