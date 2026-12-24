module
public import TFIMCKG.ExteriorRegisterReindex

/-! The same clock theorem in the tensor enumeration used by the
same-exterior entropy calculation. No modified Hamiltonian or sampler
is introduced by the change of register coordinates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem exteriorRegisterReindex_symm (e : n ≃ m) (A : Matrix m m ℂ) :
    exteriorRegisterReindex e (exteriorRegisterReindex e.symm A)=A := by
  ext i j
  simp

theorem exteriorReindexDensity_symm (e : n ≃ m) (r : FaithfulDensityMatrix m) :
    exteriorReindexDensity e (exteriorReindexDensity e.symm r)=r := by
  have h (r₁ r₂ : FaithfulDensityMatrix m) (hm : r₁.matrix=r₂.matrix) : r₁=r₂ := by
    cases r₁
    cases r₂
    cases hm
    rfl
  exact h _ _ (exteriorRegisterReindex_symm e r.matrix)

theorem exteriorRegisterReindex_norm (e : n ≃ m) (A : Matrix n n ℂ) :
    ‖exteriorRegisterReindex e A‖=‖A‖ :=
  NonUnitalStarAlgHom.norm_map (exteriorRegisterReindex e).toStarAlgHom
    (exteriorRegisterReindex e).injective A

theorem exterior_reindex_idle {s : Type*} [Fintype s] [DecidableEq s] (B : Finset s) (X : SpinCutMatrix B) :
    exteriorRegisterReindex (spinRegisterSplit B) (spinEmbedInterior B X) =
      physicalIdleEmbedding (m:=SpinConfig (SpinOutside B)) X := by
  ext i j
  rw [exteriorRegisterReindex_apply,spinEmbedInterior_entries,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem exterior_tfim_joint_modular_mismatch (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g t : ℝ)
    (r : FaithfulDensityMatrix ((SpinConfig B)×(SpinConfig (SpinOutside B))))
    (X : SpinCutMatrix B) (hXn : ‖X‖≤1) {ζ : ℝ} (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L b K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    cutHSNorm (exteriorMismatchLinear Q r t (physicalIdleEmbedding (m:=SpinConfig (SpinOutside B)) X)) ≤
      ζ+Real.exp (exteriorClockLocalExponent K g * (exteriorClockSize B.card ζ)^2+2*Real.pi*|t|)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt r.matrix)) := by
  intro e Q p
  let r₀ := exteriorReindexDensity e.symm r
  let Q₀ := hamiltonian L b K g
  let A := spinEmbedInterior B X
  let p₀ := exteriorTFIMRegionalProposal L B
  have hA : A∈spinCutAlgebra (B:Set _) := spinEmbedInterior_mem B X
  have hA' : ‖A‖≤1 := by
    rw [←exteriorRegisterReindex_norm e A,exterior_reindex_idle B,
      NonUnitalStarAlgHom.norm_map (physicalIdleEmbedding (n:=SpinConfig B) (m:=SpinConfig (SpinOutside B)))
        physicalIdleEmbedding_injective]
    exact hXn
  have H := exterior_tfim_local_modular_mismatch L B b K g t r₀ A hA hA' hζ hζ₁
  change cutHSNorm (exteriorMismatchLinear Q₀ r₀ t A) ≤
    ζ+Real.exp (exteriorClockLocalExponent K g * (exteriorClockSize B.card ζ)^2+2*Real.pi*|t|)*
      Real.sqrt (gaussianParentForm Q₀ p₀ (CFC.sqrt r₀.matrix)) at H
  rw [← exteriorRegisterReindex_hs e (exteriorMismatchLinear Q₀ r₀ t A),
    exteriorRegisterReindex_mismatch,exterior_reindex_idle B,
    ← exteriorRegisterReindex_parent e Q₀ (CFC.sqrt r₀.matrix) p₀,
    exteriorReindexDensity_sqrt] at H
  simpa only [r₀,exteriorReindexDensity_symm] using H

end TFIMCKG
