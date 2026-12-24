module
public import TFIMCKG.OrderedFKExposedFaceTrial

/-! The mesh-independent corridor constant in Lemma 3.5. The entry
contact may occupy a fraction of the time circle; interior bridges
use the full circle. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type*}

/-- Each corridor through at most D fresh columns and D spatial
edges has the displayed positive rate, when its contact time fraction
is at least `η`. No finite-energy factor is charged per mesh cell. -/
theorem orderedMeshCorridorRate_ge_contact {M D : ℕ} (S : Finset V) (F : Finset E)
    (entry : E) (he : entry ∈ F)
    (I : E → Finset (Fin (M+1))) (J : E → ℝ) (g K η : ℝ)
    (hg : 0 ≤ g) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hS : S.card ≤ D) (hF : F.card ≤ D)
    (hEntry : η ≤ ((I entry).card:ℝ)/((M:ℝ)+1))
    (hFull : ∀ e ∈ F, e ≠ entry → I e = Finset.univ)
    (hJ : ∀ e ∈ F, K ≤ J e) :
    Real.exp (-2*g*(D:ℝ)) * (1-Real.exp (-(K*η))) * (1-Real.exp (-K))^(D-1) ≤
      orderedMeshCorridorRate M S F I J g := by
  classical
  let b (e) := 1-Real.exp (-(J e*(((I e).card:ℝ)/((M:ℝ)+1))))
  let a := 1-Real.exp (-(K*η))
  let c := 1-Real.exp (-K)
  have hc0 : 0 ≤ c := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))
  have hc1 : c ≤ 1 := by dsimp [c]; linarith [Real.exp_pos (-K)]
  have hD : 0 < D := (Finset.card_pos.mpr ⟨entry,he⟩).trans_le hF
  have hF' : (F.erase entry).card ≤ D-1 := by rw [Finset.card_erase_of_mem he]; omega
  have hVit : Real.exp (-2*g*(D:ℝ)) ≤ Real.exp (-2*g*(S.card:ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hS) (by linarith)
  have hA : a ≤ b entry := by
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact mul_le_mul (hJ entry he) hEntry hη ((hK.trans (hJ entry he)))
  have hC (e) (hE : e ∈ F.erase entry) : c ≤ b e := by
    have hFull' := hFull e (Finset.mem_of_mem_erase hE) (Finset.ne_of_mem_erase hE)
    have hN : ((M:ℝ)+1) ≠ 0 := by positivity
    have hq : (((I e).card:ℝ)/((M:ℝ)+1)) = 1 := by
      rw [hFull',Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,div_self hN]
    dsimp [b,c]
    rw [hq,mul_one]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (hJ e (Finset.mem_of_mem_erase hE)))) _
  have hCa : c^(D-1) ≤ ∏ e ∈ F.erase entry, b e := by
    exact (pow_le_pow_of_le_one hc0 hc1 hF').trans
      (by rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => hc0) hC)
  have hnA : 0 ≤ a := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hK hη)))
  have hPosB : 0 ≤ b entry := hnA.trans hA
  unfold orderedMeshCorridorRate
  change _ ≤ Real.exp (-2*g*(S.card:ℝ)) * ∏ e ∈ F, b e
  rw [← Finset.mul_prod_erase _ _ he,← mul_assoc]
  exact mul_le_mul (mul_le_mul hVit hA hnA (Real.exp_pos _).le) hCa
    (pow_nonneg hc0 _) (mul_nonneg (Real.exp_pos _).le hPosB)

end TFIMCKG
