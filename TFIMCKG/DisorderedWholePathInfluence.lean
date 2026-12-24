module
public import TFIMCKG.DisorderedPathColumnReconstruction
/-! Assembly of Supplement Lemma 2.3 for arbitrary discrete
conditional laws of the neighbouring paths. The signed conditional
fields are allowed to vary with the entire neighbouring path. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {m n : ℕ} [NeZero m]
local notation "Fine" => (Fin (m*(n+1))→Bool)

def disorderedColumnMixture {Ω : Type*} [Fintype Ω] (p : Ω→ℝ) (δ : ℝ)
    (a : Ω→Fin (m*(n+1))→ℝ) (v : Fine) : ℝ :=
  ∑ e,p e*disorderedColumnLaw δ (a e) v

theorem disorderedColumnMixture_mean {Ω : Type*} [Fintype Ω] (p : Ω→ℝ)
    (δ : ℝ) (a : Ω→Fin (m*(n+1))→ℝ) (F : Fine→ℝ) :
    disorderedLawMean (disorderedColumnMixture p δ a) F =
       ∑ e,p e * disorderedLawMean (disorderedColumnLaw δ (a e)) F := by
  unfold disorderedLawMean disorderedColumnMixture
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem disorderedColumnMixture_reconstruction {Ω : Type*} [Fintype Ω] (p : Ω→ℝ) (hp : disorderedFiniteLaw p)
    (δ : ℝ) (hδ : 0<δ) (a : Ω→Fin (m*(n+1))→ℝ) (J : ℝ) (hJ : 0≤J)
    (ha : ∀ e i,|a e i|≤4*J/((m:ℝ)*(n+1))) (F : Fine→ℝ) (hF : ∀ v,|F v|≤1) :
    |disorderedLawMean (disorderedColumnMixture p δ a) F -
      disorderedLawMean (disorderedFiniteMarginal (disorderedColumnMixture p δ a) disorderedColumnGrid)
        (disorderedColumnReadout δ F)| ≤
      disorderedColumnReconstructionConstant J ((m:ℝ)*(n+1)*δ)/m := by
  rw [disorderedLawMean_marginal,disorderedColumnMixture_mean,disorderedColumnMixture_mean,
    ←Finset.sum_sub_distrib]
  simp_rw [←mul_sub,←disorderedLawMean_marginal]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let C := disorderedColumnReconstructionConstant J ((m:ℝ)*(n+1)*δ)/(m:ℝ)
  calc
    _ ≤ ∑ e,p e*C := by
      apply Finset.sum_le_sum
      intro e _
      rw [abs_mul,abs_of_nonneg (hp.1 e)]
      exact mul_le_mul_of_nonneg_left (disorderedColumnReconstruction δ hδ (a e) J hJ (ha e) F hF) (hp.1 e)
    _ = _ := by rw [←Finset.sum_mul,hp.2,one_mul]

theorem disorderedWholePathInfluence_of_grid {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (p₁ : Ω₁→ℝ) (p₂ : Ω₂→ℝ) (hp₁ : disorderedFiniteLaw p₁) (hp₂ : disorderedFiniteLaw p₂)
    (δ : ℝ) (hδ : 0<δ) (a₁ : Ω₁→Fin (m*(n+1))→ℝ) (a₂ : Ω₂→Fin (m*(n+1))→ℝ)
    (J : ℝ) (hJ : 0≤J) (ha₁ : ∀ e i,|a₁ e i|≤4*J/((m:ℝ)*(n+1)))
    (ha₂ : ∀ e i,|a₂ e i|≤4*J/((m:ℝ)*(n+1)))
    (G : ℝ)
    (hGrid : ∀ (H : (Fin m→Bool)→ℝ), (∀ σ,|H σ|≤1) →
      |disorderedLawMean (disorderedFiniteMarginal (disorderedColumnMixture p₁ δ a₁) disorderedColumnGrid) H -
        disorderedLawMean (disorderedFiniteMarginal (disorderedColumnMixture p₂ δ a₂) disorderedColumnGrid) H|≤G)
    (F : Fine→ℝ) (hF : ∀ v,|F v|≤1) :
    |disorderedLawMean (disorderedColumnMixture p₁ δ a₁) F -
      disorderedLawMean (disorderedColumnMixture p₂ δ a₂) F| ≤
        G+2*disorderedColumnReconstructionConstant J ((m:ℝ)*(n+1)*δ)/m := by
  let μ := disorderedLawMean (disorderedColumnMixture p₁ δ a₁) F
  let ν := disorderedLawMean (disorderedColumnMixture p₂ δ a₂) F
  let μ' := disorderedLawMean (disorderedFiniteMarginal (disorderedColumnMixture p₁ δ a₁) disorderedColumnGrid)
    (disorderedColumnReadout δ F)
  let ν' := disorderedLawMean (disorderedFiniteMarginal (disorderedColumnMixture p₂ δ a₂) disorderedColumnGrid)
    (disorderedColumnReadout δ F)
  have hμ : |μ-μ'|≤disorderedColumnReconstructionConstant J ((m:ℝ)*(n+1)*δ)/m :=
    disorderedColumnMixture_reconstruction p₁ hp₁ δ hδ a₁ J hJ ha₁ F hF
  have hν : |ν-ν'|≤disorderedColumnReconstructionConstant J ((m:ℝ)*(n+1)*δ)/m :=
    disorderedColumnMixture_reconstruction p₂ hp₂ δ hδ a₂ J hJ ha₂ F hF
  have hG : |μ'-ν'|≤G := hGrid _ (disorderedColumnReadout_abs δ hδ F hF)
  change |μ-ν|≤_
  calc
    _ = |(μ-μ')+(μ'-ν')-(ν-ν')| := by congr 1; ring
    _ ≤ |(μ-μ')+(μ'-ν')|+|ν-ν'| := abs_sub _ _
    _ ≤ (|μ-μ'|+|μ'-ν'|)+|ν-ν'| := by gcongr; exact abs_add_le _ _
    _ ≤ (disorderedColumnReconstructionConstant J ((m:ℝ)*(n+1)*δ)/m+G) +
        disorderedColumnReconstructionConstant J ((m:ℝ)*(n+1)*δ)/m :=
      add_le_add (add_le_add hμ hG) hν
    _ = _ := by ring
end TFIMCKG
