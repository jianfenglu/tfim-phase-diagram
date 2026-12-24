module
public import TFIMCKG.TransportHeatVector
public import TFIMCKG.TFIMSiteSum

/-! Instantiate the ordered heat-filter bound with the literal
doubled Gaussian site parents and their true Gibbs vector. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators ComplexOrder

abbrev TransportPhysicalIndex (L : ℕ) :=
  SpinConfig (Site L) × SpinConfig (Site L)

def transportEuclideanMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) : Matrix n n ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun n ℂ).toBasis (EuclideanSpace.basisFun n ℂ).toBasis T

theorem transportEuclideanMatrix_action {n : Type*} [Fintype n] [DecidableEq n]
    (T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) (v : EuclideanSpace ℂ n) :
    transportHeatAction (transportEuclideanMatrix T) v = T v := by
  apply (WithLp.ofLp_injective 2)
  have h := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun n ℂ).toBasis
    (EuclideanSpace.basisFun n ℂ).toBasis T v
  have hr (y : EuclideanSpace ℂ n) :
      (EuclideanSpace.basisFun n ℂ).toBasis.repr y = WithLp.ofLp y := by
    ext i
    exact EuclideanSpace.basisFun_repr n ℂ y i
  rw [hr,hr] at h
  exact h

theorem transportEuclideanMatrix_pos {n : Type*} [Fintype n] [DecidableEq n]
    (T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) (hT : T.IsSymmetric)
    (hpos : ∀ v, 0 ≤ (inner ℂ v (T v)).re) :
    (transportEuclideanMatrix T).PosSemidef := by
  have hH : (transportEuclideanMatrix T).IsHermitian :=
    (LinearMap.isHermitian_toMatrix_iff (EuclideanSpace.basisFun n ℂ)).2 hT
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun x => Complex.nonneg_iff.mpr ⟨?_,?_⟩)
  · let v : EuclideanSpace ℂ n := WithLp.toLp 2 x
    have h := hpos v
    rw [← transportEuclideanMatrix_action T v,EuclideanSpace.inner_eq_star_dotProduct,
      transportHeatAction,WithLp.ofLp_toLp,WithLp.ofLp_toLp,dotProduct_comm] at h
    exact h
  · have h := congrArg Complex.im (hH.star_dotProduct_mulVec_comm x x)
    change -(star x ⬝ᵥ (transportEuclideanMatrix T *ᵥ x)).im =
      (star x ⬝ᵥ (transportEuclideanMatrix T *ᵥ x)).im at h
    linarith

def transportSiteParentMatrix (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) :
    Matrix (TransportPhysicalIndex L) (TransportPhysicalIndex L) ℂ :=
  transportEuclideanMatrix (tfimSiteParent L b K g i).toLinearMap

theorem transportSiteParentMatrix_pos (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) :
    (transportSiteParentMatrix L b K g i).PosSemidef := by
  let h := hamiltonian_isHermitian L b K g
  let p (a : Fin 3) := pauliProposals L (i,a)
  apply transportEuclideanMatrix_pos
  · intro x y
    change inner ℂ (-(gaussianVectorGenerator h p x)) y =
      inner ℂ x (-(gaussianVectorGenerator h p y))
    rw [inner_neg_left,inner_neg_right,gaussianVectorGenerator_isSymmetric h p
      (fun a => pauliProposals_isHermitian L (i,a))]
  · exact (gaussianParentOperator_norm_and_pos h p
      (fun a => pauliProposals_isHermitian L (i,a))
      (fun a => norm_pauliProposals_spectral_le L i a)).2

def transportRegionalParentMatrix (L : ℕ) (b : Boundary) (K g : ℝ) (B : Finset (Site L)) :
    Matrix (TransportPhysicalIndex L) (TransportPhysicalIndex L) ℂ :=
  ∑ i ∈ B, transportSiteParentMatrix L b K g i

theorem transportRegionalParentMatrix_pos (L : ℕ) (b : Boundary) (K g : ℝ)
    (B : Finset (Site L)) : (transportRegionalParentMatrix L b K g B).PosSemidef :=
  Matrix.posSemidef_sum _ (fun i _ => transportSiteParentMatrix_pos L b K g i)

theorem transportRegionalParentMatrix_mono (L : ℕ) (b : Boundary) (K g : ℝ)
    {A B : Finset (Site L)} (hAB : A ⊆ B) :
    (transportRegionalParentMatrix L b K g B -
      transportRegionalParentMatrix L b K g A).PosSemidef := by
  unfold transportRegionalParentMatrix
  rw [← Finset.sum_sdiff hAB,add_sub_cancel_right]
  exact transportRegionalParentMatrix_pos L b K g (B \ A)

theorem transportRegionalParentMatrix_gibbsZero (L : ℕ) (b : Boundary) (K g : ℝ)
    (B : Finset (Site L)) :
    transportRegionalParentMatrix L b K g B *ᵥ WithLp.ofLp
      (gaussianVectorizeEquiv _ (gibbsSqrt _ (hamiltonian_isHermitian L b K g))) = 0 := by
  unfold transportRegionalParentMatrix
  rw [Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro i _
  let v := gaussianVectorizeEquiv _ (gibbsSqrt _ (hamiltonian_isHermitian L b K g))
  have h := congrArg WithLp.ofLp <|
    transportEuclideanMatrix_action (tfimSiteParent L b K g i).toLinearMap v
  change _ = WithLp.ofLp (tfimSiteParent L b K g i v) at h
  rw [tfimSiteParent_gibbsVector_zero] at h
  exact h

theorem transportRegionalHeat_fixes_gibbs (L : ℕ) (b : Boundary) (K g : ℝ)
    (B : Finset (Site L)) (t : ℝ) :
    let v := gaussianVectorizeEquiv _ (gibbsSqrt _ (hamiltonian_isHermitian L b K g))
    transportHeatAction (purificationHeatP (transportRegionalParentMatrix L b K g B) t) v = v := by
  intro v
  unfold transportHeatAction
  rw [purificationHeatP_fix_null t _ (transportRegionalParentMatrix_gibbsZero L b K g B)]

/-- Exact manuscript nested suffix estimate for the physical Gaussian parent. -/
theorem transportRegionalHeat_ordered_suffix (L : ℕ) (b : Boundary) (K g : ℝ)
    (B : ℕ → Finset (Site L)) (hB : Monotone B) (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (k j : ℕ) (hkj : k<j) (z : EuclideanSpace ℂ (TransportPhysicalIndex L)) :
    let P a := transportHeatAction (purificationHeatP (transportRegionalParentMatrix L b K g (B a)) (t a))
    let w := (List.range' (k+1) (j-(k+1))).foldr (fun i y => P i y) (P j z)
    ‖w-P k w‖ ≤ Real.sqrt (t k/(2*Real.exp 1*t j))*‖z‖ :=
  transportHeatMatrix_ordered_suffix_bound (fun a => transportRegionalParentMatrix L b K g (B a))
    (fun a => transportRegionalParentMatrix_pos L b K g (B a))
    (fun h => transportRegionalParentMatrix_mono L b K g (hB h)) t ht k j hkj z

end TFIMCKG
