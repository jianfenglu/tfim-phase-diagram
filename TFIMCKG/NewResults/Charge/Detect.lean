module

public import TFIMCKG.NewResults.Charge.Count
public import TFIMCKG.NewResults.Charge.Fourier

/-!
# A consistent twist tests the full cycle space

I.5.1 and I.6.1, L4676–4678 and L4742. At fixed support the
character sum detects precisely the obstruction to lifting a spin
labeling. This criterion checks every binary cycle contained in the
support, including cycles that are proper parts of a component.
-/

public section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) {P U p : E → Bool}

theorem allocationWeight_pos_iff :
    0 < allocationWeight s d U P ↔ binaryIncidence s d (binaryBit ∘ P) = 0 ∧ P ≤ U := by
  rw [allocationWeight]
  split
  next h =>
    simp only [h,true_and]
    constructor
    · intro hp e
      by_contra! hf
      have he : P e = true ∧ U e = false :=
        (show ∀ a b : Bool, b < a → a = true ∧ b = false by decide) _ _ hf
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he.1,he.2])] at hp
      exact hp.false
    · intro he
      refine Finset.prod_pos fun e _ => ?_
      specialize he e
      by_cases hu : U e = true
      · rw [ite_eq_left hu]
        norm_num
      · have hp := (show ∀ a b : Bool, a ≤ b → b ≠ true → a ≠ true by decide) _ _ he hu
        rw [ite_eq_right hu,ite_eq_right hp]
        exact zero_lt_one
  next h => simp [h]

variable [Fintype V] [DecidableEq V]

theorem fkTwistCompatible_iff_cycle (U p : E → Bool) :
    (∃ x, fkTwistCompatible s d p U x) ↔
      ∀ P, binaryIncidence s d (binaryBit ∘ P) = 0 → P ≤ U → seamCharge P p = 0 := by
  have h := sum_allocationWeight_char_eq_ite s d U p
  constructor
  · intro hc P hP hu
    rw [ite_eq_left hc] at h
    have hh := sub_eq_zero.mpr h.symm
    rw [← Finset.sum_sub_distrib] at hh
    have h₀ (Q : E → Bool) :
        0 ≤ allocationWeight s d U Q - allocationWeight s d U Q *
          simonChar false (seamCharge Q p) := by
      have ht := allocationWeight_nonneg s d U Q
      rw [simonChar]
      split <;> simp [spin]
      linarith
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun Q _ => h₀ Q)).mp hh P (Finset.mem_univ _)
    by_contra hf
    simp only [simonChar,ite_eq_right hf,show spin false = -1 by rfl,mul_neg,mul_one] at he
    linarith only [he,(allocationWeight_pos_iff s d).mpr ⟨hP,hu⟩]
  · intro hc
    by_contra hn
    rw [ite_eq_right hn] at h
    have he (P : E → Bool) :
        allocationWeight s d U P * simonChar false (seamCharge P p) = allocationWeight s d U P := by
      rcases (allocationWeight_nonneg s d U P).eq_or_lt with hp|hp
      · rw [← hp,zero_mul]
      · obtain ⟨hP,hU⟩ := (allocationWeight_pos_iff s d).mp hp
        rw [hc P hP hU,simonChar_zero,mul_one]
    simp_rw [he] at h
    have h' := sum_allocationWeight s d U
    rw [h,mul_zero] at h'
    exact (by positivity : (0:ℝ) < 2 ^ Fintype.card (Quotient (fkClusterSetoid s d U))).ne h'

theorem signedRatio_eq_cycle_average (J : E → ℝ) (p : E → Bool) :
    signedRatio s d J p =
      fkFreeAverage s d J (fun U =>
        if ∀ P, binaryIncidence s d (binaryBit ∘ P) = 0 → P ≤ U → seamCharge P p = 0
        then 1 else 0) := by
  rw [signedRatio,exp_fieldLogZ_twist_sub_eq_fkFreeAverage]
  congr 1
  funext U
  simp only [fkTwistCompatible_iff_cycle]

/-- A flat support passes the componentwise test. Restrict the
compatible coloring to the components selected by c. -/
theorem supportNeutral_of_compatible
    (hP : binaryIncidence s d (binaryBit ∘ P) = 0) (hu : P ≤ U)
    (h : ∃ x, fkTwistCompatible s d p U x) : supportNeutral s d P U p := by
  intro c hc
  obtain ⟨x,hx⟩ := h
  let t := fun e => p e && c (s e)
  have he : ∃ y, fkTwistCompatible s d t U y := by
    refine ⟨fun i => x i && c i, fun e hw => ?_⟩
    have hz : (P ⊔ U) e = true := by rw [sup_eq_right.mpr hu]; exact hw
    dsimp only [t]
    rw [hx e hw,hc e hz]
    exact (show ∀ a b u : Bool, ((a ^^ b) && u) = ((a && u) ^^ (b && u)) by decide) _ _ _
  have ht := (fkTwistCompatible_iff_cycle s d U t).mp he P hP hu
  simpa only [seamCharge,t,binaryBit_and,mul_assoc] using ht

omit [Fintype E] in
theorem xor_le_union (A B ω : E → Bool) : exteriorSpinXor A B ≤ A ⊔ B ⊔ ω :=
  fun _ => (show ∀ x y z : Bool, (x ^^ y) ≤ x ⊔ y ⊔ z by decide) _ _ _

end TFIMCKG
