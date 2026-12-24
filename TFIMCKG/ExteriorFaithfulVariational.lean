module
public import TFIMCKG.ExteriorHamiltonianSplit

/-! All analytic and geometric inputs in the faithful-state variational
bound paid for the original TFIM model. Three freely tunable positive
numbers remain, with exact explicit budgets and no global spectrum loss. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker BigOperators

def exteriorRegionalEnergyUniform : ℝ :=
  exteriorClockProposalScale^2 *
    (∫ z : ℝ,gaussianWeight z*(1+Real.exp (z/2+1/4))^2) *
    (∫ v : ℝ, 2*Real.exp (-(2*Real.pi)* |v|))

theorem exteriorRegionalEnergyUniform_nonneg : 0≤exteriorRegionalEnergyUniform := by
  unfold exteriorRegionalEnergyUniform
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun z=>mul_nonneg (gaussianWeight_pos z).le (sq_nonneg _)))
    (integral_nonneg fun _=>by positivity)

theorem exterior_tfim_variational_faithful
    (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g : ℝ)
    (ρ τ : FaithfulDensityMatrix (SpinConfig B × SpinConfig (SpinOutside B)))
    (hτ : exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix)
    {δ t ζ : ℝ} (hd : 0<δ) (hd₁ : δ<1) (ht : 0<t) (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L b K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian
      (exteriorRegisterReindex e).toStarAlgHom (hamiltonian_isHermitian L b K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    let E := gaussianParentForm Q p (CFC.sqrt ρ.matrix)
    let N := (3*(B.card:ℝ))*exteriorRegionalEnergyUniform
    let d := (2:ℝ)^B.card
    let v := 2*Real.sqrt (16*(Real.log (2+d^2/δ))^4+384)
    let u := (10*max |K| |g|)^2*(B.card:ℝ)*((B.card:ℝ)+1)
    let c := Real.exp (exteriorClockLocalExponent K g * (exteriorClockSize B.card ζ)^2+2*Real.pi* |t|)
    umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)≤
      (-(1-δ)*Real.log (1-δ)-δ*Real.log δ+2*δ*Real.log d+2*δ*(5*max |K| |g| *(B.card:ℝ))) +
      (1+d)*(2*d^2*((ζ+c*Real.sqrt (2*E+4*δ*N))/t+t*(u+v))) := by
  intro e Q hQ p E N d v u c
  let H := exteriorRegisterReindex e (exteriorTouchedHamiltonian L b B K g)
  obtain ⟨V,hQV⟩ := exterior_hamiltonian_tensor_split L b B K g
  have hu₀ : 0≤u := by unfold u;positivity
  have hc : 0≤c := Real.exp_nonneg _
  have hp (j : B×Fin 3) : (p j).IsHermitian :=
    physicalEmbedding_hermitian (exteriorRegisterReindex e).toStarAlgHom (pauliProposals_isHermitian L _)
  have hu (j : B×Fin 3) : ‖p j‖≤1 := by
    unfold p
    rw [exteriorRegisterReindex_norm]
    exact norm_pauliProposals_spectral_le L _ _
  have hdCard : (Fintype.card (SpinConfig B):ℝ)=d := by simp [d,SpinConfig]
  have hnCard : (Fintype.card (B×Fin 3):ℝ)=3*(B.card:ℝ) := by simp [mul_comm]
  have Hbound : ‖H‖≤5*max |K| |g| *(B.card:ℝ) := by
    unfold H
    rw [exteriorRegisterReindex_norm]
    exact exterior_touched_hamiltonian_norm L b B K g
  have F := exterior_variational_flow ρ τ hτ hQ H V hQV p hp hu hd hd₁ ht hζ.le hc hu₀
    (exterior_joint_double_ad L b B K g) (fun X hX =>
      exterior_tfim_joint_modular_mismatch L B b K g t (exteriorMixture ρ δ hd hd₁.le) X hX hζ hζ₁)
  dsimp only at F
  rw [hdCard,hnCard] at F
  have hN : (3*(B.card:ℝ))*(‖(gaussianNormalization:ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2))^2 *
      (∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2) *
      (∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi) * |v|)) = N := by
    unfold N exteriorRegionalEnergyUniform exteriorClockProposalScale
    ring
  rw [hN] at F
  apply F.trans
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left Hbound (by positivity)

end TFIMCKG
