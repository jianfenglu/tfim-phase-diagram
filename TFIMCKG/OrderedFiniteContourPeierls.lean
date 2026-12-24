module
public import TFIMCKG.OrderedFiniteContourCost
public import TFIMCKG.OrderedRateEnvelope
public import Mathlib.Algebra.Ring.GeomSum

/-! Finite union over contour supports grouped by their length. A
measured no-crossing event is charged in exactly its normalized
Born (or finite-wave) law; no unrelated comparison ensemble is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {Ω E I : Type*} [Fintype Ω]

theorem orderedMeasuredEventMass_finset_union_le (w : Ω→ℝ) (hw : ∀ ω,0≤w ω)
    (T : Finset I) (P : I→Ω→Prop) :
    orderedMeasuredEventMass w (fun ω => ∃ i∈T,P i ω)≤
      ∑ i∈T,orderedMeasuredEventMass w (P i) := by
  unfold orderedMeasuredEventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hh : ∃ i∈T,P i ω
  · obtain ⟨i,hi,hiP⟩ := hh
    have hL := Finset.single_le_sum (f:=fun j => if P j ω then w ω else 0)
      (fun j _ => by by_cases h : P j ω <;> simp [h,hw ω]) hi
    simpa [show ∃ i∈T,P i ω from ⟨i,hi,hiP⟩,hiP] using hL
  · simpa only [hh,ite_false] using
      (Finset.sum_nonneg (fun i (_ : i∈T) => by by_cases h : P i ω <;> simp [h,hw ω]) :
        0≤∑ i∈T,if P i ω then w ω else 0)

theorem orderedMeasured_no_cross_contour_sum
    (w : Ω→ℝ) (hw : ∀ ω,0≤w ω) (Closed : E→Ω→Prop)
    (N K M : ℕ) (q : ℝ) (hq : 0≤q) (h3 : 3*q<1)
    (F : ℕ→Finset (Finset E)) (Bad : Ω→Prop)
    (hCover : ∀ ω,Bad ω→∃ k∈Finset.Ico N K,∃ C∈F k,∀ e∈C,Closed e ω)
    (hCard : ∀ k∈Finset.Ico N K,(F k).card≤M*3^k)
    (hSize : ∀ k∈Finset.Ico N K,∀ C∈F k,k≤C.card)
    (hCost : ∀ C : Finset E,orderedMeasuredEventMass w (fun ω => ∀ e∈C,Closed e ω)≤q^C.card) :
    orderedMeasuredEventMass w Bad≤(M:ℝ)*(3*q)^N/(1-3*q) := by
  have hq₁ : q≤1 := by linarith
  have hs : (∑ k∈Finset.Ico N K,(3*q)^k)≤(3*q)^N/(1-3*q) := by
    by_cases hn : N≤K
    · apply (le_div_iff₀ (by linarith : 0<1-3*q)).mpr
      rw [geom_sum_Ico_mul_neg _ hn]
      exact sub_le_self _ (pow_nonneg (by positivity) _)
    · have hEmpty : Finset.Ico N K=∅ := Finset.Ico_eq_empty_of_le (by omega)
      rw [hEmpty,Finset.sum_empty]
      exact div_nonneg (pow_nonneg (by positivity) _) (by linarith)
  calc
    _ ≤ orderedMeasuredEventMass w (fun ω => ∃ k∈Finset.Ico N K,∃ C∈F k,∀ e∈C,Closed e ω) :=
      orderedMeasuredEventMass_mono w hw hCover
    _ ≤ ∑ k∈Finset.Ico N K,
        orderedMeasuredEventMass w (fun ω => ∃ C∈F k,∀ e∈C,Closed e ω) :=
      orderedMeasuredEventMass_finset_union_le w hw _ _
    _ ≤ ∑ k∈Finset.Ico N K,(M:ℝ)*(3*q)^k := by
      apply Finset.sum_le_sum
      intro k hk
      calc
        _ ≤ ∑ C∈F k,orderedMeasuredEventMass w (fun ω => ∀ e∈C,Closed e ω) :=
          orderedMeasuredEventMass_finset_union_le w hw _ _
        _ ≤ ∑ _C∈F k,q^k := Finset.sum_le_sum (fun C hC =>
          (hCost C).trans (pow_le_pow_of_le_one hq hq₁ (hSize k hk C hC)))
        _ = ((F k).card:ℝ)*q^k := by simp [nsmul_eq_mul]
        _ ≤ (M:ℝ)*(3*q)^k := by
          have hMk : ((F k).card:ℝ)≤(M:ℝ)*(3:ℝ)^k := by exact_mod_cast hCard k hk
          rw [mul_pow,← mul_assoc]
          exact mul_le_mul_of_nonneg_right hMk (pow_nonneg hq _)
    _ = (M:ℝ)*(∑ k∈Finset.Ico N K,(3*q)^k) := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg M)).trans_eq (by rw [mul_div_assoc])

end TFIMCKG
