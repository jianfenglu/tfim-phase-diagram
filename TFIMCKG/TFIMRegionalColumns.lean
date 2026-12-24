module
public import TFIMCKG.SpinTensorSplit
public import TFIMCKG.RegionalColumnReindex

/-! Exponentially local Kraus columns for the literal TFIM regional
Gaussian CKG evolution on its original spin Hilbert space. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator CStarAlgebra MatrixOrder ComplexOrder Kronecker BigOperators

set_option maxHeartbeats 1000000 in
/-- Both physical Kraus endpoint lists are near strictly interior tensor
operators in *collective* column norm. The constant does not depend on volume,
boundary condition, Kraus count, region, or buffer. -/
theorem tfimRegional_localized_dual_columns (K g : ℝ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ C ∧ ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L))
      (r : ℕ), 0 < r → (∀ x ∈ B, spinLightConeBall b x r ⊆ S) → ∀ (t : ℝ) (ht : 0 ≤ t),
    let Φ := tfimRegionalSemigroupCP L b K g B t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let Ω := (gibbsSqrt_posDef (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)).isUnit.unit
    let E := regionalMatrixReindex (spinRegisterSplit S)
    let ε := t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))
    ∃ A D : SpinConfig (Site L) × SpinConfig (Site L) → SpinCutMatrix S,
      ‖regionalKrausColumn (fun a => Γ a - E.symm (A a ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))))‖ ≤ Real.sqrt (2*ε) ∧
      ‖regionalKrausColumn (fun a => entropyKrausDual Ω (Γ a) - E.symm (D a ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))))‖ ≤ Real.sqrt (2*ε) := by
  obtain ⟨θ,C,hθ,hle,hC,hp⟩ := tfimRegional_remote_exp K g
  refine ⟨θ,C,hθ,hle,hC,?_⟩
  intro L b B S r hr hS t ht
  let Q := hamiltonian L b K g
  let H : Q.IsHermitian := hamiltonian_isHermitian L b K g
  let p := fun a : B × Fin 3 => pauliProposals L (a.1.1,a.2)
  let Φ := tfimRegionalSemigroupCP L b K g B t ht
  let Γ := entropyCanonicalKraus Φ.toLinearMap
  let Ω := (gibbsSqrt_posDef Q H).isUnit.unit
  let e := spinRegisterSplit S
  let E := regionalMatrixReindex e
  let ε := t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))
  have hfix (u : ↥(unitary (SpinCutMatrix (SpinOutside S)))) :
      let v := E.symm ((1 : SpinCutMatrix S) ⊗ₖ (u : SpinCutMatrix (SpinOutside S)))
      ‖v-Φ v‖ ≤ ε := by
    let w := (1 : SpinCutMatrix S) ⊗ₖ (u : SpinCutMatrix (SpinOutside S))
    let v := E.symm w
    have hm : v ∈ spinCutAlgebra ((↑S : Set (Site L))ᶜ) := spinEmbedExterior_mem S _
    have hd (x : Site L) (hx : x ∈ B) : Disjoint (↑S : Set (Site L))ᶜ
        (spinLightConeBall b x r : Set (Site L)) :=
      Set.disjoint_left.mpr fun _ hout hin => hout (hS x hx hin)
    have hh := hp L b B r hr _ hd v hm t ht
    have hv : E v = w := E.apply_symm_apply w
    have hw : ‖w‖ = 1 := by
      let wu : ↥(unitary (Matrix (SpinConfig S × SpinConfig (SpinOutside S)) (SpinConfig S × SpinConfig (SpinOutside S)) ℂ)) := ⟨w, Matrix.kronecker_mem_unitary (one_mem (unitary _)) u.2⟩
      exact CStarRing.norm_coe_unitary wu
    have hnorm : ‖v‖ = 1 := by
      calc
        _ = ‖E v‖ := (norm_regionalMatrixReindex e v).symm
        _ = 1 := hv ▸ hw
    rw [hnorm,mul_one] at hh
    exact hh
  have hΩ : (Ω : SpinCutMatrix (Site L)) = gibbsSqrt Q H := IsUnit.unit_spec _
  have hH : ((Ω : SpinCutMatrix (Site L))).IsHermitian := hΩ ▸ (gibbsSqrt_posDef Q H).isHermitian
  have hΓ := entropyCanonicalKraus_of_unital_cp Φ
    (gaussianRegionalSemigroupCP_unital H p (fun _ => pauliProposals_isHermitian L _) t ht)
  have hΦ (X) : Φ X = entropyKrausChannel Γ X := hΓ.1 X
  have hk (X Y : SpinCutMatrix (Site L)) : entropyKrausKMS Ω X (entropyKrausChannel Γ Y) =
      entropyKrausKMS Ω (entropyKrausChannel Γ X) Y := by
    rw [← hΦ, ← hΦ, hΩ]
    exact gaussianRegionalSemigroupCP_kms H p (fun _ => pauliProposals_isHermitian L _) t ht X Y
  have hd (X) := entropyKrausChannel_eq_dual_of_kms_symmetric Ω hH Γ hk X
  have hu := entropyKrausDual_complete_of_kms_symmetric Ω hH Γ hk hΓ.2
  obtain ⟨A,hA⟩ := regionalKraus_exists_split_column e Γ hΓ.2 ε (fun u => by
    dsimp only; rw [← hΦ]; exact hfix u)
  obtain ⟨D,hD⟩ := regionalKraus_exists_split_column e _ hu ε (fun u => by
    dsimp only; rw [← hd, ← hΦ]; exact hfix u)
  exact ⟨A,D,hA,hD⟩

end TFIMCKG
