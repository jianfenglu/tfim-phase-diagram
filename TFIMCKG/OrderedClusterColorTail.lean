module
public import TFIMCKG.OrderedEdwardsSokal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The exact fair-cluster-color tail used for the two-block sign
comparison. The bound uses the weighted cluster sizes, not independent
site colors. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {C : Type*} [Fintype C]

def orderedClusterColorSum (w : C → ℝ) (color : C → Bool) : ℝ :=
  ∑ c, w c * spin (color c)

def orderedClusterColorMass (P : (C → Bool) → Prop) : ℝ :=
  (∑ color : C → Bool, if P color then (1:ℝ) else 0) / (2:ℝ)^Fintype.card C

theorem orderedClusterColor_mgf (w : C → ℝ) (t : ℝ) :
    (∑ color : C → Bool, Real.exp (t*orderedClusterColorSum w color)) / (2:ℝ)^Fintype.card C =
      ∏ c, Real.cosh (t*w c) := by
  classical
  let f : C → Bool → ℝ := fun c a => Real.exp (t*w c*spin a)
  have hsum : (∑ color : C → Bool, Real.exp (t*orderedClusterColorSum w color)) =
      ∑ color : C → Bool, ∏ c, f c (color c) := by
    apply Finset.sum_congr rfl
    intro a _
    unfold orderedClusterColorSum
    rw [Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro c _
    simp only [f,mul_assoc]
  rw [hsum,show (∑ color : C → Bool, ∏ c, f c (color c)) = ∏ c, ∑ a, f c a by
    simpa only [Fintype.piFinset_univ] using (Finset.sum_prod_piFinset (Finset.univ : Finset Bool) f)]
  have hcosh (c : C) : (∑ z, f c z) = 2*Real.cosh (t*w c) := by
    rw [Fintype.sum_bool]
    unfold f
    rw [Real.cosh_eq]
    simp [spin]
    ring
  simp_rw [hcosh]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  field_simp

theorem orderedClusterColor_mgf_le (w : C → ℝ) (t : ℝ) :
    (∑ color : C → Bool, Real.exp (t*orderedClusterColorSum w color)) / (2:ℝ)^Fintype.card C ≤
      Real.exp (t^2 * (∑ c, (w c)^2)/2) := by
  rw [orderedClusterColor_mgf]
  calc
    _ ≤ ∏ c, Real.exp ((t*w c)^2/2) :=
      Finset.prod_le_prod₀ (fun c _ => (Real.cosh_pos _).le)
        (fun c _ => Real.cosh_le_exp_half_sq _)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring

theorem orderedClusterColor_oneSide_le (w : C → ℝ) (a B : ℝ)
    (ha : 0 ≤ a) (hB : 0 < B) (hSum : ∑ c, (w c)^2 ≤ B) :
    orderedClusterColorMass (fun color => a ≤ orderedClusterColorSum w color) ≤
      Real.exp (-a^2/(2*B)) := by
  let t := a/B
  have ht : 0 ≤ t := div_nonneg ha hB.le
  have hpoint (z : C → Bool) :
      Real.exp (t*a) * (if a ≤ orderedClusterColorSum w z then (1:ℝ) else 0) ≤
        Real.exp (t*orderedClusterColorSum w z) := by
    split_ifs with hz
    · simpa using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht)
    · simp [Real.exp_nonneg]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (C → Bool))) (fun z _ => hpoint z)
  rw [← Finset.mul_sum] at hsum
  have hZ : 0 < (2:ℝ)^Fintype.card C := by positivity
  have hL := div_le_div_of_nonneg_right hsum hZ.le
  rw [mul_div_assoc] at hL
  have hmg := orderedClusterColor_mgf_le w t
  have h := hL.trans (hmg.trans (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSum (sq_nonneg t)) (by norm_num))))
  change Real.exp (t*a) * orderedClusterColorMass (fun z => a ≤ orderedClusterColorSum w z) ≤
    Real.exp (t^2*B/2) at h
  have ht' : 0 < Real.exp (t*a) := Real.exp_pos _
  have hh : orderedClusterColorMass (fun z => a ≤ orderedClusterColorSum w z) ≤
      Real.exp (t^2*B/2) / Real.exp (t*a) :=
    (le_div_iff₀ ht').mpr (by rw [mul_comm]; exact h)
  rw [← Real.exp_sub] at hh
  have he : t^2*B/2 - t*a = -a^2/(2*B) := by
    dsimp [t]
    field_simp
    ring
  rwa [he] at hh

theorem orderedClusterColor_abs_le (w : C → ℝ) (a B : ℝ)
    (ha : 0 ≤ a) (hB : 0 < B) (hSum : ∑ c, (w c)^2 ≤ B) :
    orderedClusterColorMass (fun color => a ≤ |orderedClusterColorSum w color|) ≤
      2*Real.exp (-a^2/(2*B)) := by
  let v := fun c => -w c
  have hsumneg (z : C → Bool) : orderedClusterColorSum v z = -orderedClusterColorSum w z := by
    simp [v,orderedClusterColorSum,Finset.sum_neg_distrib]
  have hU := orderedClusterColor_oneSide_le w a B ha hB hSum
  have hD := orderedClusterColor_oneSide_le v a B ha hB (by simpa [v] using hSum)
  have hu : orderedClusterColorMass (fun color => a ≤ |orderedClusterColorSum w color|) ≤
      orderedClusterColorMass (fun color => a ≤ orderedClusterColorSum w color) +
      orderedClusterColorMass (fun color => a ≤ orderedClusterColorSum v color) := by
    unfold orderedClusterColorMass
    rw [← add_div,← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro z _
    by_cases hz₁ : a ≤ orderedClusterColorSum w z <;> by_cases hz₂ : a ≤ orderedClusterColorSum v z
    · simp [hz₁,hz₂,le_abs.mpr (Or.inl hz₁)]
    · simp [hz₁,hz₂,le_abs.mpr (Or.inl hz₁)]
    · have hz : a ≤ |orderedClusterColorSum w z| := le_abs.mpr (Or.inr (hsumneg z ▸ hz₂))
      simp [hz₁,hz₂,hz]
    · have hz : ¬a ≤ |orderedClusterColorSum w z| := by
        intro h
        rcases le_abs.mp h with h|h
        · exact hz₁ h
        · exact hz₂ ((hsumneg z).symm ▸ h)
      simp [hz₁,hz₂,hz]
  linarith only [hu,hU,hD]

/-- Squared cluster occupancy for a family of internal small clusters:
the number of sites, not the number of clusters, is the cost. -/
theorem orderedClusterColor_weighted_square_budget (w : C → ℝ) (B N : ℝ)
    (h0 : ∀ c, 0 ≤ w c) (hB : ∀ c, w c ≤ B) (hN : ∑ c, w c ≤ N) (hb : 0 ≤ B) :
    (∑ c, (w c)^2) ≤ B*N := by
  calc
    _ ≤ ∑ c, B*w c := Finset.sum_le_sum fun c _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hB c) (h0 c)
    _ = B*(∑ c, w c) := (Finset.mul_sum ..).symm
    _ ≤ B*N := mul_le_mul_of_nonneg_left hN hb

end TFIMCKG
