module

public import TFIMCKG.SpinDoubledSupport
public import TFIMCKG.GaussianExactGap

/-! # Identifying the ordered Rayleigh infimum with the KMS spectral gap

The coordinate conventions for the doubled CKG generator and the ordered
Gibbs witness differ by a unitary pair-swap. In particular the infimum
in the ordered variational estimate is the actual Gaussian CKG KMS gap.
-/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped BigOperators Matrix InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- Swap between the row-first and column-first coordinates of a doubled vector. -/
def orderedVectorSwap : EuclideanSpace ℂ (DoubledSpin ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (DoubledSpin ι) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm _ _)

@[simp] theorem orderedVectorSwap_gibbs {Q : SpinCutMatrix ι} (hQ : Q.IsHermitian) :
    orderedVectorSwap (orderedGibbsVector Q hQ) = gaussianVectorizeEquiv _ (gibbsSqrt Q hQ) := rfl

/-- The two coordinate swaps (on operators and vectors) intertwine exactly. -/
theorem orderedVectorSwap_act (M : Matrix (DoubledSpin ι) (DoubledSpin ι) ℂ)
    (v : EuclideanSpace ℂ (DoubledSpin ι)) :
    orderedVectorSwap (act (orderedPairSwap M) v) = act M (orderedVectorSwap v) := by
  apply WithLp.ofLp_injective
  funext u
  change (WithLp.ofLp (act (orderedPairSwap M) v)) (u.2,u.1) = _
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  change (∑ j : DoubledSpin ι, M u (j.2,j.1) * v j) =
    ∑ j : DoubledSpin ι, M u j * v (j.2,j.1)
  exact (Equiv.prodComm (SpinConfig ι) (SpinConfig ι)).sum_comp (fun j => M u j * v (j.2,j.1))

/-- This equality is about the full physical generator, not some positive
constant in a finite-dimensional Poincaré inequality. The empty box is
excluded because there are no nonconstant directions there. -/
theorem tfim_orderedRayleigh_sInf_eq_KMSGap (L : ℕ) (b : Boundary) (K g : ℝ)
    (hL : 0 < L) :
    sInf (orderedRayleighSet
      (orderedGaussianParentMatrix (hamiltonian_isHermitian L b K g) (pauliProposals L))
      (orderedGibbsVector _ (hamiltonian_isHermitian L b K g))) =
        tfimGaussianKMSGap L b K g := by
  let δ := tfimGaussianKMSGap L b K g
  let T := tfimGaussianVectorGenerator L b K g
  let u := tfimGaussianGibbsVector L b K g
  let Ω := orderedGibbsVector _ (hamiltonian_isHermitian L b K g)
  let M := orderedGaussianParentMatrix (hamiltonian_isHermitian L b K g) (pauliProposals L)
  let S := orderedVectorSwap (ι := Site L)
  have hS : S Ω = u := rfl
  have hact (v) : S (act M v) = -T (S v) := by
    change orderedVectorSwap (act (orderedPairSwap _) v) = _
    rw [orderedVectorSwap_act, StarAlgEquiv.apply_symm_apply]
    rfl
  have hEnergy (v) : (inner ℂ v (act M v)).re = -(inner ℂ (S v) (T (S v))).re := by
    rw [← S.inner_map_map v (act M v), hact, inner_neg_right, Complex.neg_re]
  have hOrth (v) : inner ℂ Ω v = inner ℂ u (S v) := by
    rw [← hS, S.inner_map_map]
  obtain ⟨hδ, hEig, hBound, _⟩ := tfimGaussianKMSGap_characterization L b K g hL
  change 0 < δ at hδ
  change Module.End.HasEigenvalue T ((-δ : ℝ) : ℂ) at hEig
  change ∀ v, inner ℂ u v = 0 → δ * ‖v‖^2 ≤ -(inner ℂ v (T v)).re at hBound
  have hleast : IsLeast (orderedRayleighSet M Ω) δ := by
    constructor
    · obtain ⟨x, hx, hx0⟩ := hEig.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff] at hx
      have hu : T u = 0 := by
        change gaussianVectorGenerator _ (pauliProposals L) (gaussianVectorizeEquiv _
          (gibbsSqrt _ (hamiltonian_isHermitian L b K g))) = 0
        rw [gaussianVectorGenerator_vec, gaussianDoubledGenerator_gibbsSqrt _ _
          (pauliProposals_isHermitian L), map_zero]
      have hs : T.IsSymmetric := gaussianVectorGenerator_isSymmetric _ _ (pauliProposals_isHermitian L)
      have hux : inner ℂ u x = 0 := by
        have hh := hs u x
        rw [hu, hx, inner_zero_left, inner_smul_right] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hδ.ne'))
      refine ⟨S.symm x, ?_, ?_, ?_⟩
      · exact (map_ne_zero_iff S.symm S.symm.injective).mpr hx0
      · rw [hOrth, S.apply_symm_apply]
        exact hux
      · rw [hEnergy, S.apply_symm_apply, S.symm.norm_map, hx, inner_smul_right,
          inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
        have hR : ((‖x‖ : ℂ)^2).re = ‖x‖^2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        change -(-δ * ((‖x‖ : ℂ)^2).re) / ‖x‖^2 = δ
        rw [hR, neg_mul, neg_neg, mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx0))]
    · rintro y ⟨v, hv, hvu, rfl⟩
      rw [hOrth] at hvu
      rw [hEnergy]
      apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))).mpr
      simpa only [S.norm_map] using hBound (S v) hvu
  exact hleast.csInf_eq

end TFIMCKG
