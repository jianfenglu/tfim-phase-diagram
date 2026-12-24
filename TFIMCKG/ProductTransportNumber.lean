module
public import TFIMCKG.ProductTensorNumber
public import TFIMCKG.GaussianCutOperatorNorm

/-! Exact change of frame in the transported number estimate, Appendix A
Section 6.1. The time-dependent transport enters as a genuine Hilbert-space
unitary. The physical trial input and the physical weighted-commutator
column are not assumed to have positive or diagonal coefficients. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators Kronecker

variable {n a κ : Type*} [Fintype n] [Fintype a] [Fintype κ] [DecidableEq n] [DecidableEq a]

/-- Matrix of the conjugated (pulled-back) physical superoperator. -/
def excitationPullback (W : EuclideanSpace ℂ a ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n×n))
    (B : Module.End ℂ (EuclideanSpace ℂ (n×n))) : Matrix a a ℂ :=
  Matrix.toEuclideanLin.symm (W.symm.toLinearEquiv.conj B)

/-- Exact multiplications defining B_A in Appendix A after vectorization. -/
def excitationPhysicalAction (R : (Matrix n n ℂ)ˣ) (A : Matrix n n ℂ) :
    Module.End ℂ (EuclideanSpace ℂ (n×n)) :=
  (gaussianVectorizeEquiv n).conj
    (LinearMap.mulLeft ℂ ((R : Matrix n n ℂ)*A*(↑(R⁻¹) : Matrix n n ℂ)) -
     LinearMap.mulRight ℂ ((↑(R⁻¹) : Matrix n n ℂ)*A*(R : Matrix n n ℂ)))

@[simp] theorem excitationPhysicalAction_vec (R : (Matrix n n ℂ)ˣ) (A Y : Matrix n n ℂ) :
    excitationPhysicalAction R A (gaussianVectorizeEquiv n Y)=
      gaussianVectorizeEquiv n (entropyWeightedComm R A Y) := by
  rw [excitationPhysicalAction,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

omit [DecidableEq n] in
theorem excitationPullback_mulVec (W : EuclideanSpace ℂ a ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n×n))
    (B : Module.End ℂ (EuclideanSpace ℂ (n×n))) (y : a→ℂ) :
    (excitationPullback W B).mulVec y=WithLp.ofLp (W.symm (B (W (WithLp.toLp 2 y)))) := by
  change WithLp.ofLp (Matrix.toEuclideanLin (excitationPullback W B) (WithLp.toLp 2 y))=_
  rw [excitationPullback,LinearEquiv.apply_symm_apply]; rfl

theorem excitationPullback_weighted_mass (W : EuclideanSpace ℂ a ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n×n))
    (R : (Matrix n n ℂ)ˣ) (A : κ→Matrix n n ℂ) (Y : Matrix n n ℂ) :
    excitationColumnMass (fun j=>excitationPullback W (excitationPhysicalAction R (A j)))
      (WithLp.ofLp (W.symm (gaussianVectorizeEquiv n Y))) =
    ∑j, entropyTransportHSquared (entropyWeightedComm R (A j) Y) := by
  apply Finset.sum_congr rfl; intro j _
  rw [excitationPullback_mulVec]
  simp only [WithLp.toLp_ofLp,LinearIsometryEquiv.apply_symm_apply,excitationPhysicalAction_vec]
  change (∑i,‖WithLp.ofLp (W.symm (gaussianVectorizeEquiv n (entropyWeightedComm R (A j) Y))) i‖^2)=_
  rw [←EuclideanSpace.norm_sq_eq,LinearIsometryEquiv.norm_map,gaussianVectorize_norm_sq,
    entropyTransportHSquared,trace_conjTranspose_mul_eq_gaussianHSNormSq,Complex.ofReal_re]

/-- The exact physical number expectation in the W-transported product frame. -/
def excitationTransportedNumber {L : ℕ}
    (W : EuclideanSpace ℂ (ExcConfig (Site L)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n×n)) (Y : Matrix n n ℂ) : ℝ :=
  excitationNumberMass excitationSites (WithLp.ofLp (W.symm (gaussianVectorizeEquiv n Y)))

/-- A conjugated tensor cut on the doubled lattice yields the transported
number-form bound on the unmodified weighted commutator against every
physical Hilbert--Schmidt input. The common constant depends on neither the
number of sites nor the joint Kraus rank. The cut can in turn be obtained
from an amplified transport-locality statement; ordinary componentwise
locality is not presumed to imply it. -/
theorem weightedComm_number_of_transport_cuts :
    ∃ D : ℝ, 0≤D ∧ ∀ (L : ℕ) (b : Boundary) {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
      (W : EuclideanSpace ℂ (ExcConfig (Site L)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n×n))
      (R : (Matrix n n ℂ)ˣ) (A : Site L→κ→Matrix n n ℂ) (C : ℝ), 0≤C →
    W (WithLp.toLp 2 (Pi.single (0 : ExcConfig (Site L)) (1:ℂ))) =
      gaussianVectorizeEquiv n ((R : Matrix n n ℂ)*(R : Matrix n n ℂ)) →
    let K x j := excitationPullback W (excitationPhysicalAction R (A x j))
    (∀ (x : Site L) (k : ℕ),
      let S := spinLightConeBall b x k
      let e := (excitationSplit S).symm
      ∃ T : κ→Matrix (ExcConfig S) (ExcConfig S) ℂ,∀z,
        excitationColumnMass (fun j=>(K x j).submatrix e e-(T j ⊗ₖ (1 : Matrix (ExcConfig (SpinOutside S)) _ ℂ))) z
        ≤(C/(1+(k:ℝ))^4)^2*excitationVectorMass z) →
    ∀Y, ∑x,∑j,entropyTransportHSquared (entropyWeightedComm R (A x j) Y) ≤
      (D*C)^2*excitationTransportedNumber W Y := by
  classical
  obtain ⟨D,hD,h⟩ := productNumber_bound_of_tensor_cuts
  refine ⟨D,hD,?_⟩
  intro L b n κ _ _ _ W R A C hC hW K hloc Y
  have hΩ (x : Site L) (j : κ) : (K x j).mulVec (Pi.single (0 : ExcConfig (Site L)) 1)=0 := by
    change (excitationPullback W (excitationPhysicalAction R (A x j))).mulVec _=_
    rw [excitationPullback_mulVec,hW,excitationPhysicalAction_vec,entropyWeightedComm_mul_self]
    simp
  have hh := h L b K C hC hΩ hloc (WithLp.ofLp (W.symm (gaussianVectorizeEquiv n Y)))
  change (∑x,excitationColumnMass (fun j=>excitationPullback W (excitationPhysicalAction R (A x j)))
    (WithLp.ofLp (W.symm (gaussianVectorizeEquiv n Y))))≤_ at hh
  simpa only [excitationPullback_weighted_mass,excitationTransportedNumber] using hh

end TFIMCKG
