module
public import TFIMCKG.EntropyTransport

/-! The local commutator expansion and residual identity of the
purification transport, before supplying estimates on the filters. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Topology
open Filter

section Algebra
variable {A : Type*} [Ring A]

def purificationTransportIterate (S : A) (P : ℕ → A) : ℕ → A
  | 0 => S
  | j+1 => P j * purificationTransportIterate S P j * P j

def purificationTransportTerm (S : A) (P : ℕ → A) (j : ℕ) : A :=
  purificationTransportIterate S P j * P j - P j * purificationTransportIterate S P j

def purificationTransportResidual (S : A) (P : ℕ → A) (j : ℕ) : A :=
  (1 + P j) * purificationTransportIterate S P j * (1 - P j)

theorem purificationTransportIterate_star [StarRing A] (S : A) (P : ℕ → A)
    (hS : star S = S) (hP : ∀ j, star (P j) = P j) (j : ℕ) :
    star (purificationTransportIterate S P j) = purificationTransportIterate S P j := by
  induction j with
  | zero => exact hS
  | succ j ih => simp only [purificationTransportIterate, star_mul, hP, ih, mul_assoc]

theorem purificationTransportTerm_star [StarRing A] (S : A) (P : ℕ → A)
    (hS : star S = S) (hP : ∀ j, star (P j) = P j) (j : ℕ) :
    star (purificationTransportTerm S P j) = -purificationTransportTerm S P j := by
  simp only [purificationTransportTerm, star_sub, star_mul, hP,
    purificationTransportIterate_star S P hS hP, neg_sub]

theorem purificationTransport_residual_identity (S : A) (P : ℕ → A) (j : ℕ) :
    purificationTransportIterate S P j -
      purificationTransportTerm S P j -
      purificationTransportIterate S P (j+1) =
        purificationTransportResidual S P j := by
  simp only [purificationTransportTerm, purificationTransportIterate, purificationTransportResidual]
  noncomm_ring

theorem purificationTransport_term_on_fixed (S : A) (P : ℕ → A) (j : ℕ)
    (Ω : A) (hP : P j * Ω = Ω) :
    purificationTransportTerm S P j * Ω =
      purificationTransportIterate S P j * Ω -
      purificationTransportIterate S P (j+1) * Ω := by
  simp only [purificationTransportTerm, purificationTransportIterate, sub_mul, mul_assoc, hP]

/-- The finite analogue of the two identities in Proposition 5.5.
There is no assumption on the magnitudes or support of the filters. -/
theorem purificationTransport_finite_expansion (S : A) (P : ℕ → A) (n : ℕ) :
    (∑ j ∈ Finset.range n, purificationTransportTerm S P j) +
      (∑ j ∈ Finset.range n, purificationTransportResidual S P j) =
       S - purificationTransportIterate S P n := by
  induction n with
  | zero => simp [purificationTransportIterate]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [show (∑ j ∈ Finset.range n, purificationTransportTerm S P j) +
          purificationTransportTerm S P n +
          ((∑ j ∈ Finset.range n, purificationTransportResidual S P j) +
            purificationTransportResidual S P n) =
        ((∑ j ∈ Finset.range n, purificationTransportTerm S P j) +
          (∑ j ∈ Finset.range n, purificationTransportResidual S P j)) +
        (purificationTransportTerm S P n + purificationTransportResidual S P n) by abel,
      ih, ←purificationTransport_residual_identity]
    abel

theorem purificationTransport_finite_on_fixed (S : A) (P : ℕ → A) (n : ℕ)
    (Ω : A) (hP : ∀ j, P j * Ω = Ω) :
    (∑ j ∈ Finset.range n, purificationTransportTerm S P j) * Ω =
      S * Ω - purificationTransportIterate S P n * Ω := by
  induction n with
  | zero => simp [purificationTransportIterate]
  | succ n ih =>
    simp only [Finset.sum_range_succ,add_mul,ih,
      purificationTransport_term_on_fixed S P n Ω (hP n)]
    abel

end Algebra

section Analysis
variable {A : Type*} [NormedRing A]

theorem purificationTransport_infinite_expansion (S : A) (P : ℕ → A)
    (hzero : Tendsto (purificationTransportIterate S P) atTop (𝓝 0))
    (ht : Summable (purificationTransportTerm S P))
    (hr : Summable (purificationTransportResidual S P)) :
    (∑' j, purificationTransportTerm S P j) +
      (∑' j, purificationTransportResidual S P j) = S := by
  have hleft := ht.hasSum.tendsto_sum_nat.add hr.hasSum.tendsto_sum_nat
  have hright := (tendsto_const_nhds (x := S)).sub hzero
  have he : (fun n => (∑ j ∈ Finset.range n, purificationTransportTerm S P j) +
      (∑ j ∈ Finset.range n, purificationTransportResidual S P j)) =
      fun n => S - purificationTransportIterate S P n :=
    funext (purificationTransport_finite_expansion S P)
  rw [he] at hleft
  simpa only [sub_zero] using tendsto_nhds_unique hleft hright

theorem purificationTransport_infinite_on_fixed (S : A) (P : ℕ → A)
    (hzero : Tendsto (purificationTransportIterate S P) atTop (𝓝 0))
    (ht : Summable (purificationTransportTerm S P))
    (Ω : A) (hP : ∀ j, P j * Ω = Ω) :
    (∑' j, purificationTransportTerm S P j) * Ω = S * Ω := by
  have hleft := ht.hasSum.tendsto_sum_nat.mul_const Ω
  have hright := (tendsto_const_nhds (x := S*Ω)).sub (hzero.mul_const Ω)
  have he :
      (fun n => (∑ j ∈ Finset.range n, purificationTransportTerm S P j) * Ω) =
        fun n => S * Ω - purificationTransportIterate S P n * Ω :=
    funext (fun n => purificationTransport_finite_on_fixed S P n Ω hP)
  rw [he] at hleft
  simpa only [zero_mul,sub_zero] using tendsto_nhds_unique hleft hright

end Analysis
section Summability
variable {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A]

theorem purificationTransport_summable_of_iterate (S : A) (P : ℕ → A)
    (hP : ∀ j, ‖P j‖ ≤ 1)
    (hA : Summable fun j => ‖purificationTransportIterate S P j‖) :
    Summable (purificationTransportTerm S P) ∧
      Summable (purificationTransportResidual S P) := by
  constructor
  · apply (hA.add hA).of_norm_bounded
    intro j
    unfold purificationTransportTerm
    have hn : 0 ≤ ‖purificationTransportIterate S P j‖ := norm_nonneg _
    refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans ?_))
    · have hh := mul_le_mul_of_nonneg_left (hP j) hn
      simpa using hh
    · have hh := mul_le_mul_of_nonneg_right (hP j) hn
      simpa using hh
  · apply (hA.mul_left 4).of_norm_bounded
    intro j
    have hp : ‖1 + P j‖ ≤ 2 := by
      have h := norm_add_le (1:A) (P j)
      rw [norm_one] at h
      linarith [hP j]
    have hm : ‖1 - P j‖ ≤ 2 := by
      have h := norm_sub_le (1:A) (P j)
      rw [norm_one] at h
      linarith [hP j]
    unfold purificationTransportResidual
    calc
      ‖(1+P j)*purificationTransportIterate S P j*(1-P j)‖ ≤
          ‖(1+P j)*purificationTransportIterate S P j‖ * ‖1-P j‖ := norm_mul_le _ _
      _ ≤ (‖1+P j‖ * ‖purificationTransportIterate S P j‖) * ‖1-P j‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (2 * ‖purificationTransportIterate S P j‖) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) hm (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem purificationTransport_residue_from_summability (S : A) (P : ℕ → A)
    (hP : ∀ j, ‖P j‖ ≤ 1)
    (hA : Summable fun j => ‖purificationTransportIterate S P j‖) :
    (∑' j, purificationTransportTerm S P j) +
      (∑' j, purificationTransportResidual S P j) = S := by
  obtain ⟨ht,hr⟩ := purificationTransport_summable_of_iterate S P hP hA
  have hz : Tendsto (purificationTransportIterate S P) atTop (𝓝 0) := by
    simpa only [Nat.cofinite_eq_atTop] using hA.of_norm.tendsto_cofinite_zero
  exact purificationTransport_infinite_expansion S P hz ht hr

end Summability
end TFIMCKG
