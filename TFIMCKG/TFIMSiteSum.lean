module
public import TFIMCKG.TFIMGaussianLocality

/-! Exact grouping of the original proposal-indexed generator by sites. -/
@[expose] public noncomputable section

namespace TFIMCKG

open scoped BigOperators Matrix

private def cutConjugateLinear {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (E : V ≃ₗ[ℂ] W) :
    (V →ₗ[ℂ] V) →ₗ[ℂ] (W →ₗ[ℂ] W) where
  toFun A := E.toLinearMap.comp (A.comp E.symm.toLinearMap)
  map_add' A B := by ext x; simp
  map_smul' c A := by ext x; simp

private theorem gaussianParent_linear_sum_prod
    {n α β : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype α] [Fintype β]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : α × β → Matrix n n ℂ)
    (hp : ∀ j, (p j).IsHermitian) :
    (∑ i : α, -gaussianVectorGenerator hQ (fun j : β => p (i,j))) =
      -gaussianVectorGenerator hQ p := by
  let E := (kmsSandwichEquiv Q hQ).trans (gaussianVectorizeEquiv n)
  let A := gaussianHeisenbergLinearMap hQ p
  let B (i : α) := gaussianHeisenbergLinearMap hQ (fun j : β => p (i,j))
  have hsum : (∑ i : α, B i) = A := by
    apply LinearMap.ext
    intro X
    simp only [B, A, LinearMap.sum_apply,
      gaussianHeisenbergLinearMap_apply hQ _ (fun j : β => hp (_,j)),
      gaussianHeisenbergLinearMap_apply hQ p hp]
    symm
    rw [gaussianHeisenberg_eq_sum_proposals hQ p X, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      (gaussianHeisenberg_eq_sum_proposals hQ (fun j : β => p (i,j)) X).symm
  change (∑ i : α, -cutConjugateLinear E (B i)) = -cutConjugateLinear E A
  rw [Finset.sum_neg_distrib, ← map_sum, hsum]

/-- The literal original Gaussian generator is the sum of its three-Pauli site terms. -/
theorem sum_tfimSiteParent (L : ℕ) (b : Boundary) (K g : ℝ) :
    (∑ i : Site L, tfimSiteParent L b K g i) =
      (-gaussianVectorGenerator (hamiltonian_isHermitian L b K g)
        (pauliProposals L)).toContinuousLinearMap :=
by
  simp only [tfimSiteParent, ← map_sum]
  rw [gaussianParent_linear_sum_prod (hamiltonian_isHermitian L b K g)
    (pauliProposals L) (pauliProposals_isHermitian L)]

end TFIMCKG
