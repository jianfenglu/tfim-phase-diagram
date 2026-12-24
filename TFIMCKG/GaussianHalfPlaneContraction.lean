module
public import TFIMCKG.GaussianCutOperatorNorm
public import TFIMCKG.GaussianSpectralSign
public import TFIMCKG.PhysicalSemigroupTraceDual
import all TFIMCKG.TraceMixing
import all TFIMCKG.OrderedTrotterLimit
import all TFIMCKG.GaussianOperatorIdentity

/-! Complex half-plane contraction for the genuine doubled generator,
and the explicit finite-volume cost of the physical operator norm. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace BigOperators
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

theorem gaussianVectorGenerator_halfplane {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (z : ℂ) (hz : 0≤z.re)
    (v : EuclideanSpace ℂ (n×n)) : ‖NormedSpace.exp (z • (gaussianVectorGenerator hQ p).toContinuousLinearMap) v‖≤‖v‖ := by
  classical
  let T := gaussianVectorGenerator hQ p
  have hT := gaussianVectorGenerator_isSymmetric hQ p hp
  let N := Module.finrank ℂ (EuclideanSpace ℂ (n×n))
  let B := hT.eigenvectorBasis (rfl : Module.finrank ℂ (EuclideanSpace ℂ (n×n))=N)
  let e := hT.eigenvalues (rfl : Module.finrank ℂ (EuclideanSpace ℂ (n×n))=N)
  let F := NormedSpace.exp (z • T.toContinuousLinearMap)
  have hF (i : Fin N) : F (B i)=Complex.exp (z * (e i:ℂ)) • B i := by
    apply endExp_apply_of_eigenvector
    change z • T (B i)=(z*(e i:ℂ)) • B i
    rw [show T (B i)=(e i:ℂ) • B i from hT.apply_eigenvectorBasis rfl i,smul_smul]
  have hco (i : Fin N) : inner ℂ (B i) (F v)=Complex.exp (z*(e i:ℂ))*inner ℂ (B i) v := by
    nth_rw 1 [←B.sum_repr' v]
    rw [map_sum,inner_sum]
    simp only [map_smul,hF,inner_smul_right,orthonormal_iff_ite.mp B.orthonormal]
    simp [mul_comm]
  have hcoe (i : Fin N) : ‖inner ℂ (B i) (F v)‖≤‖inner ℂ (B i) v‖ := by
    obtain ⟨r,he,hr⟩ := gaussianVectorGenerator_eigenvalue_nonpos hQ p hp (hT.hasEigenvalue_eigenvalues rfl i)
    have her : e i=r := Complex.ofReal_injective he
    rw [hco,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,her]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hz hr))
  apply le_of_sq_le_sq _ (norm_nonneg v)
  rw [←B.sum_sq_norm_inner_right (F v),←B.sum_sq_norm_inner_right v]
  exact Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hcoe i) 2

theorem opNorm_le_gaussianVectorize (X : Matrix n n ℂ) : ‖X‖≤‖gaussianVectorizeEquiv n X‖ := by
  let A := Xᴴ*X
  have hA : A.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have hs := CStarAlgebra.norm_mem_spectrum_of_nonneg A hA.nonneg
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨i,hi⟩ := hs
  have h := Finset.single_le_sum (fun (j:n) (_ : j∈Finset.univ)=>hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  rw [hi] at h
  have ht := congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
  simp only [Complex.re_sum] at ht
  change A.trace.re = ∑ j,hA.isHermitian.eigenvalues j at ht
  rw [←ht] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [gaussianVectorize_norm_sq,pow_two,←Matrix.l2_opNorm_conjTranspose_mul_self X]
  simpa only [A,trace_conjTranspose_mul_eq_gaussianHSNormSq,Complex.ofReal_re] using h

theorem gaussianVectorize_le_card_opNorm (X : Matrix n n ℂ) :
    ‖gaussianVectorizeEquiv n X‖≤Real.sqrt (Fintype.card n :ℝ)*‖X‖ := by
  have hHS (Y : Matrix n n ℂ) : ‖gaussianVectorizeEquiv n Y‖=cutHSNorm Y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (cutHSNorm_nonneg _)).mp
    rw [gaussianVectorize_norm_sq,cutHSNorm_sq]
  have hone : cutHSNorm (1 : Matrix n n ℂ)=Real.sqrt (Fintype.card n:ℝ) := by
    apply (sq_eq_sq₀ (cutHSNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [cutHSNorm_sq,Real.sq_sqrt (by positivity)]
    simp [gaussianHSNormSq,Matrix.one_apply,apply_ite (norm (E:=ℂ)),ite_pow]
  rw [hHS,mul_comm]
  have hh := cutHSNorm_mul_left X (1 : Matrix n n ℂ)
  rwa [mul_one,hone] at hh

private def ghWeight (Q : Matrix n n ℂ) := NormedSpace.exp (-((1/4:ℝ) • Q))
private def ghInverse (Q : Matrix n n ℂ) := NormedSpace.exp ((1/4:ℝ) • Q)

omit [Nonempty n] in
private theorem ghFix (Q : Matrix n n ℂ) : ghInverse Q*ghWeight Q=1 ∧ ghWeight Q*ghInverse Q=1 := by
  let A := (1/4:ℝ) • Q
  change NormedSpace.exp A*NormedSpace.exp (-A)=1 ∧ NormedSpace.exp (-A)*NormedSpace.exp A=1
  constructor
  · rw [←Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,add_neg_cancel,NormedSpace.exp_zero]
  · rw [←Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left,neg_add_cancel,NormedSpace.exp_zero]

private theorem ghNorm (Q : Matrix n n ℂ) :
    ‖ghInverse Q‖≤Real.exp (‖Q‖/4) ∧ ‖ghWeight Q‖≤Real.exp (‖Q‖/4) := by
  unfold ghInverse ghWeight
  constructor <;> apply (norm_banach_exp_le _).trans <;>
    apply Real.exp_le_exp.mpr <;> simp [norm_smul] <;> linarith

/-- Explicit right-half-plane bound for the physical operator norm;
only its logarithm will enter the smoothing estimate. -/
theorem gaussianHeisenberg_halfplane {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (z : ℂ) (hz : 0≤z.re) :
    ‖NormedSpace.exp (z • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap)‖≤
      Real.sqrt (Fintype.card n:ℝ)*Real.exp ‖Q‖ := by
  let H := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
  let T := (gaussianVectorGenerator hQ p).toContinuousLinearMap
  let u := ghWeight Q
  let v := ghInverse Q
  let c : ℝ := (Real.sqrt (Real.sqrt (partitionFunction Q)))⁻¹
  have hc : 0<c := by dsimp [c];positivity [partitionFunction_pos Q hQ]
  let J := ((kmsSandwichEquiv Q hQ).trans (gaussianVectorizeEquiv n)).toLinearMap.toContinuousLinearMap
  have hi (A : Matrix n n ℂ) : J ((z • H) A)=(z • T) (J A) := by
    change gaussianVectorizeEquiv n (kmsSandwichEquiv Q hQ (z • gaussianHeisenbergLinearMap hQ p A))=z • gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n (kmsSandwichEquiv Q hQ A))
    rw [map_smul,map_smul,gaussianVectorGenerator_vec,kmsSandwichEquiv_apply,kmsSandwichEquiv_apply,
      gaussianDoubledGenerator_kmsSandwich hQ p hp,gaussianHeisenbergLinearMap_apply hQ p hp]
  have hj (A : Matrix n n ℂ) : J A=((c*c:ℝ):ℂ) • gaussianVectorizeEquiv n (u*A*u) := by
    change gaussianVectorizeEquiv n (kmsSandwich Q hQ A)=_
    have hroot : gibbsFourthRoot Q hQ=(c:ℂ) • u := by
      change c • u=(c:ℂ) • u;exact RCLike.real_smul_eq_coe_smul (K:=ℂ) c u
    rw [kmsSandwich,hroot,Matrix.smul_mul,smul_mul_smul_comm,map_smul,Complex.ofReal_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  let Y := NormedSpace.exp (z • H) X
  let d := Real.sqrt (Fintype.card n:ℝ)
  let w := Real.exp (‖Q‖/4)
  have h := gaussianVectorGenerator_halfplane hQ p hp z hz (J X)
  rw [←endExp_intertwine _ _ J hi X] at h
  change ‖J Y‖≤‖J X‖ at h
  rw [hj,hj,norm_smul,norm_smul] at h
  have hh := (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (mul_pos hc hc).ne'))).mp h
  have hu : ‖u‖≤w := (ghNorm Q).2
  have hv : ‖v‖≤w := (ghNorm Q).1
  have hprod (A B C : Matrix n n ℂ) : ‖A*B*C‖≤‖A‖*‖B‖*‖C‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hident : v*(u*Y*u)*v=Y := by
    have hvu := (ghFix Q).1;have huv := (ghFix Q).2
    change v*u=1 at hvu;change u*v=1 at huv
    calc v*(u*Y*u)*v=(v*u)*Y*(u*v) := by noncomm_ring
         _ = Y := by rw [hvu,huv,one_mul,mul_one]
  calc
    ‖Y‖ = ‖v*(u*Y*u)*v‖ := congrArg norm hident.symm
    _ ≤ w*‖u*Y*u‖*w := (hprod ..).trans (by gcongr)
    _ ≤ w*‖gaussianVectorizeEquiv n (u*X*u)‖*w := by gcongr;exact (opNorm_le_gaussianVectorize _).trans hh
    _ ≤ w*(d*(w*‖X‖*w))*w := by
      gcongr
      exact (gaussianVectorize_le_card_opNorm _).trans (mul_le_mul_of_nonneg_left ((hprod ..).trans (by gcongr)) (Real.sqrt_nonneg _))
    _ = (d*Real.exp ‖Q‖)*‖X‖ := by
      calc _ = d*(w*w*w*w)*‖X‖ := by ring
           _ = _ := by dsimp [w];rw [←Real.exp_add,←Real.exp_add,←Real.exp_add];congr 3;ring

end TFIMCKG
