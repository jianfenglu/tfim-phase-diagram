module
public import TFIMCKG.CompressedInformationProjection
/-! The variational energy inequality of Theorem 4.1, used in exactly
its natural-language form (all competitors with the same exterior),
implies the low-energy state projection. No optimizer or tilt is
assumed to exist in this interface. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
variable {s m : Type*} [Fintype s] [DecidableEq s] [Fintype m] [DecidableEq m] [Nonempty m]

def compressedStaticFourOne (D W : Finset s) {Q : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ} (hQ : Q.IsHermitian)
    (E : FaithfulDensityMatrix (SpinConfig D×m)→ℝ) (c : ℝ) : Prop :=
  ∀ρ τ : FaithfulDensityMatrix (SpinConfig D×m),compressedMomentsMatch D W ρ τ →
    ∀η : ℝ,0<η → η<1/2 →
    let σ := gibbsDensity Q hQ
    umegakiEntropy ρ σ-umegakiEntropy τ σ ≤ η+Real.exp (c*(1+(W.card:ℝ)+Real.log (1/η))^2)*Real.sqrt (E ρ)

theorem compressedProjection_from_four_one (D W : Finset s) {Q : Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ} (hQ : Q.IsHermitian)
    (E : FaithfulDensityMatrix (SpinConfig D×m)→ℝ) (c : ℝ) (h41 : compressedStaticFourOne D W hQ E c)
    (ρ : FaithfulDensityMatrix (SpinConfig D×m)) (η : ℝ) (hη : 0<η) (hη₂ : η<1/2) :
    ∃V,∃hV : V.IsHermitian, compressedExterior D W V ∧
      let γ := gibbsDensity (Q+V) (hQ.add hV)
      let σ := gibbsDensity Q hQ
      umegakiEntropy ρ σ-umegakiEntropy γ σ ≤ η+Real.exp (c*(1+(W.card:ℝ)+Real.log (1/η))^2)*Real.sqrt (E ρ) ∧
      ((ρ.matrix-γ.matrix)*V).trace.re=0 ∧ compressedMomentsMatch D W ρ γ := by
  obtain ⟨V,hV,hExt,hm,_⟩ := compressedExterior_information_projection D W ρ hQ
  exact ⟨V,hV,hExt,h41 ρ _ hm η hη hη₂,hm V hV hExt,hm⟩

end TFIMCKG
