module
public import TFIMCKG.OrderedDyadicPhysicalArms
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Charge only the dyadic scales below the target. This bound uses
a single ambient measure throughout, not independent arm events. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators

private theorem ordered_nat_pow_two_bound (p : ℕ) (hp : 1≤p) : (2:ℝ)≤2^p := by
  simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hp)

theorem ordered_dyadic_failure_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (A F : ℕ → Set Ω) (p : ℕ) (hp : 1≤p) (D : ℝ) (hD : 0≤D)
    (J r : ℕ) (hr : 0<r)
    (hStep : ∀ i<J, A (2^i*r) \ A (2^(i+1)*r) ⊆ F (2^i*r))
    (hBound : ∀ i<J, μ.real (F (2^i*r))≤D/((2^i*r:ℕ):ℝ)^p) :
    μ.real (A r \ A (2^J*r)) ≤ (2*D)/(r:ℝ)^p := by
  induction J generalizing r with
  | zero =>
    simpa [measureReal_empty] using (show 0≤(2*D)/(r:ℝ)^p by positivity)
  | succ J ih =>
    have hRecS (i : ℕ) : 2^i*(2*r)=2^(i+1)*r := by rw [pow_succ']; ring
    have hRecT (i : ℕ) : 2^(i+1)*(2*r)=2^(i+1+1)*r := hRecS (i+1)
    have hSubStep (i : ℕ) (hi : i<J) :
        A (2^i*(2*r)) \ A (2^(i+1)*(2*r)) ⊆ F (2^i*(2*r)) := by
      simpa only [hRecS,hRecT] using hStep (i+1) (by omega)
    have hSubBound (i : ℕ) (hi : i<J) :
        μ.real (F (2^i*(2*r)))≤D/((2^i*(2*r):ℕ):ℝ)^p := by
      simpa only [hRecS] using hBound (i+1) (by omega)
    have hNext := ih (2*r) (by omega) hSubStep hSubBound
    have hHere : μ.real (A r \ A (2*r))≤D/(r:ℝ)^p := by
      apply (measureReal_mono ?_).trans
        (show μ.real (F r)≤D/(r:ℝ)^p from by simpa using hBound 0 (by omega))
      simpa using hStep 0 (by omega)
    have hCover : A r \ A (2^(J+1)*r) ⊆
        (A r \ A (2*r)) ∪ (A (2*r) \ A (2^(J+1)*r)) := by
      intro x hx
      by_cases h : x∈A (2*r)
      · exact Or.inr ⟨h,hx.2⟩
      · exact Or.inl ⟨hx.1,h⟩
    have hContract : (2*D)/((2*r:ℕ):ℝ)^p≤D/(r:ℝ)^p := by
      push_cast
      rw [mul_pow]
      rw [← div_div]
      exact div_le_div_of_nonneg_right
        ((div_le_iff₀ (by positivity)).mpr
          (by nlinarith only [mul_le_mul_of_nonneg_right (ordered_nat_pow_two_bound p hp) hD]))
        (by positivity)
    have hNext' : μ.real (A (2*r) \ A (2^(J+1)*r)) ≤ D/(r:ℝ)^p :=
      (by simpa only [hRecS] using hNext.trans hContract)
    calc
      _ ≤ μ.real (A r \ A (2*r)) + μ.real (A (2*r) \ A (2^(J+1)*r)) :=
        (measureReal_mono hCover).trans (measureReal_union_le _ _)
      _ ≤ _ := (add_le_add hHere hNext').trans_eq (by rw [← add_div]; ring)

/-- If T is not itself dyadic, no additional full doubling is
needed once an arm to the next dyadic radius is available. -/
theorem ordered_dyadic_failure_to_target {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (A F : ℕ → Set Ω) (p : ℕ) (hp : 1≤p) (D : ℝ) (hD : 0≤D)
    (J r T : ℕ) (hr : 0<r) (hT : T≤2^J*r)
    (hAnti : A (2^J*r)⊆A T)
    (hStep : ∀ i<J, A (2^i*r) \ A (2^(i+1)*r) ⊆ F (2^i*r))
    (hBound : ∀ i<J, μ.real (F (2^i*r))≤D/((2^i*r:ℕ):ℝ)^p) :
    μ.real (A r \ A T)≤(2*D)/(r:ℝ)^p := by
  have hDiff : A r \ A T ⊆ A r \ A (2^J*r) := fun _ hx => ⟨hx.1,fun h => hx.2 (hAnti h)⟩
  exact (measureReal_mono hDiff).trans
    (ordered_dyadic_failure_sum μ A F p hp D hD J r hr hStep hBound)

end TFIMCKG
