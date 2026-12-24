module
public import TFIMCKG.TransportTemperatureRay
public import TFIMCKG.GaussianWorstCaseTraceMixing

/-! Final implication of a verified entropy transport budget. This
combines, but does not assume or assert, the missing physical
transport and transported-number comparison. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set

theorem entropyTransport_endpoint_budget (F f' : ℝ → ℝ) (A B e : ℝ)
    (hcont : ContinuousOn F (Icc (0:ℝ) 1))
    (hF : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt F (f' s) (Ici s) s)
    (hinit : F 0 ≤ A*e) (hder : ∀ s ∈ Ico (0:ℝ) 1, f' s ≤ B*e) :
    F 1 ≤ (A+B)*e := by
  let ℓ (t : ℝ) := A*e+t*(B*e)
  have hℓ : Continuous ℓ := by dsimp [ℓ]; fun_prop
  have hℓ' (s : ℝ) : HasDerivAt ℓ (B*e) s := by
    simpa [ℓ] using ((hasDerivAt_id s).mul_const (B*e)).const_add (A*e)
  have hb := image_le_of_deriv_right_le_deriv_boundary hcont hF
    (B := ℓ) (by simpa [ℓ] using hinit) hℓ.continuousOn
    (fun s _ => (hℓ' s).hasDerivWithinAt) hder (x:=1) ⟨zero_le_one,le_rfl⟩
  simpa only [ℓ,one_mul,add_mul] using hb

open scoped Matrix Matrix.Norms.L2Operator
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

/-- Terminal MLSI for the original Gaussian generator from exactly
the endpoint budgets needed by the transport proof. The test state is
arbitrary and need not be diagonal. -/
theorem gaussianMLSI_from_transport_budget {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (P : ι → Matrix n n ℂ) (A B D κ : ℝ)
    (hAB : 0 < A+B) (hD : 0 < D) (hκ : 0 < κ)
    (E : FaithfulDensityMatrix n → ℝ)
    (hprod : ∀ ρ, κ*E ρ ≤ gaussianEntropyProduction hQ P ρ)
    (htransport : ∀ ρ : FaithfulDensityMatrix n, ∃ (F f' : ℝ→ℝ) (e : ℝ),
      F 1 = umegakiEntropy ρ (gibbsDensity Q hQ) ∧
      ContinuousOn F (Icc (0:ℝ) 1) ∧
      (∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt F (f' s) (Ici s) s) ∧
      F 0 ≤ A*e ∧
      (∀ s ∈ Ico (0:ℝ) 1, f' s ≤ B*e) ∧ e ≤ D*E ρ) :
    ∀ ρ : FaithfulDensityMatrix n,
      (κ/((A+B)*D))*umegakiEntropy ρ (gibbsDensity Q hQ) ≤
        gaussianEntropyProduction hQ P ρ := by
  intro ρ
  obtain ⟨F,f',e,hend,hcont,hF,hinit,hder,he⟩ := htransport ρ
  have h := (entropyTransport_endpoint_budget F f' A B e hcont hF hinit hder).trans
    (mul_le_mul_of_nonneg_left he hAB.le)
  rw [hend] at h
  have hα : 0 < κ/((A+B)*D) := div_pos hκ (mul_pos hAB hD)
  apply (mul_le_mul_of_nonneg_left h hα.le).trans
  have hh : κ/((A+B)*D)*((A+B)*(D*E ρ)) = κ*E ρ := by
    field_simp [hAB.ne',hD.ne']
  rw [hh]
  exact hprod ρ

end TFIMCKG
