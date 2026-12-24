module

public import TFIMCKG.SpinDoubledSupport
public import TFIMCKG.TFIMSiteSum

/-! # The ordered variational estimate for the actual CKG parent

Only the static witness hypotheses and its exceptional Gibbs probability
remain. The parent, its cut, its support, its norm, its frustration-free
property and its uniform approximation are all theorems here. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate map taking a CKG operator to its matrix in the convention
used by the ordered witness. It is a spectral-norm isometry. -/
def orderedParentCoordinateEquiv :
    (EuclideanSpace ℂ (DoubledSpin ι) →L[ℂ] EuclideanSpace ℂ (DoubledSpin ι)) ≃⋆ₐ[ℂ]
      Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm.trans orderedPairSwap

@[simp] theorem orderedParentCoordinateEquiv_norm
    (A : EuclideanSpace ℂ (DoubledSpin ι) →L[ℂ] EuclideanSpace ℂ (DoubledSpin ι)) :
    ‖orderedParentCoordinateEquiv A‖ = ‖A‖ :=
by
  change ‖orderedPairSwap ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A)‖ = _
  rw [norm_orderedPairSwap, ← Matrix.l2_opNorm_toEuclideanCLM, StarAlgEquiv.apply_symm_apply]

theorem orderedGaussianParentMatrix_isHermitian {κ : Type*} [Fintype κ]
    {Q : SpinCutMatrix ι} (hQ : Q.IsHermitian)
    (p : κ → SpinCutMatrix ι) (hp : ∀ i, (p i).IsHermitian) :
    (orderedGaussianParentMatrix hQ p).IsHermitian := by
  let A := (-gaussianVectorGenerator hQ p).toContinuousLinearMap
  have hA : IsSelfAdjoint A := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change inner ℂ (-(gaussianVectorGenerator hQ p x)) y = inner ℂ x (-(gaussianVectorGenerator hQ p y))
    rw [inner_neg_left, inner_neg_right, gaussianVectorGenerator_isSymmetric hQ p hp x y]
  exact hA.map orderedParentCoordinateEquiv

/-- For each pair of physical parameters the spatial-cut constants are uniform
over both boundary conventions and all square sizes. This is the variational
bound for the literal full parent, not an abstract sum of purported local
operators. No source of decay for the bad-set probability is assumed here. -/
theorem tfim_orderedParent_rayleigh_of_witness (K g : ℝ) :
    ∃ M C c : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ 0 < c ∧
      ∀ (L : ℕ) (b : Boundary) (r : ℕ) (_hr : 0 < r)
        (good : Set (SpinConfig (Site L))) (F : SpinConfig (Site L) → ℝ),
        let Q := hamiltonian L b K g
        let hQ := hamiltonian_isHermitian L b K g
        let p := orderedGibbsBadMass Q hQ good
        (∀ s, |F s| ≤ 1) → (∀ s ∈ good, |F s| = 1) →
        (gibbsState Q hQ * Matrix.diagonal (fun s => (F s : ℂ))).trace = 0 →
        (∀ i : Site L, stableOffRegion (spinLightConeBall b i r : Set (Site L)) good F) → p < 1 →
        sInf (orderedRayleighSet (orderedGaussianParentMatrix hQ (pauliProposals L))
          (orderedGibbsVector Q hQ)) ≤
          2 * (L : ℝ)^2 * (M*p + C*Real.exp (-c*(r:ℝ)))/(1-p) := by
  obtain ⟨M, hM, hsize⟩ := tfimSiteParent_uniform_size_cut_pos
  obtain ⟨C, c, hC, hc, hcut⟩ := tfimSiteParent_cut_norm_exp K g
  refine ⟨M, C, c, hM, hC, hc, ?_⟩
  intro L b r hr good F Q hQ p hF hUnit hCenter hStable hp
  let G := fun i : Site L => orderedParentCoordinateEquiv (tfimSiteParent L b K g i)
  let T := fun i : Site L => orderedParentCoordinateEquiv (tfimSiteCutParent L b K g i r)
  let ε := C*Real.exp (-c*(r:ℝ))
  have herr (i : Site L) : ‖G i - T i‖ ≤ ε := by
    dsimp only [G, T]
    rw [← map_sub, orderedParentCoordinateEquiv_norm]
    exact hcut _ _ _ _ hr
  have hnorm (i : Site L) : ‖T i‖ ≤ M := by
    dsimp only [T]
    rw [orderedParentCoordinateEquiv_norm]
    have h := (hsize L b K g i r).1
    linarith [norm_nonneg (tfimSiteParent L b K g i)]
  have hsupp (i : Site L) : doubledSupportedIn (spinLightConeBall b i r : Set _) (T i) :=
    tfim_orderedCutParent_supported _ _ _ _ _ _ (mem_spinLightConeBall_center _ _ hr)
  have hHerm (i : Site L) : (G i).IsHermitian :=
    orderedGaussianParentMatrix_isHermitian hQ (fun a : Fin 3 => pauliProposals L (i,a))
      (fun a => pauliProposals_isHermitian L (i,a))
  have hnull (i : Site L) : Matrix.toEuclideanCLM (𝕜 := ℂ) (G i) (orderedGibbsVector Q hQ) = 0 :=
    orderedGaussianParentMatrix_gibbs_null hQ (fun a : Fin 3 => pauliProposals L (i,a))
      (fun a => pauliProposals_isHermitian L (i,a))
  have hs := orderedGibbsWitness_global_rayleigh_bound hQ (fun i => (spinLightConeBall b i r : Set _))
    good F G T M ε hM (mul_nonneg hC (Real.exp_pos _).le) hF hUnit hCenter
    hsupp hStable hHerm hnull hnorm herr hp
  have hsum : ∑ i, G i = orderedGaussianParentMatrix hQ (pauliProposals L) := by
    simp only [G, ← map_sum, sum_tfimSiteParent]
    rfl
  rw [hsum, card_site] at hs
  simpa only [Nat.cast_pow] using hs

end TFIMCKG
