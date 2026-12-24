module
public import TFIMCKG.EntropyFlowExactTrajectory
public import Mathlib.Topology.Algebra.Module.Star

/-! A real structure for the entropy transport on Hilbert–Schmidt space,
and its propagation in both time orientations. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

def entropyFlowHilbertStar (n : Type*) [Fintype n] [DecidableEq n] :
    EuclideanSpace ℂ (n×n) →L[ℝ] EuclideanSpace ℂ (n×n) :=
  let e := (gaussianVectorizeEquiv n).toContinuousLinearEquiv
  (e.toContinuousLinearMap.restrictScalars ℝ).comp
    (((starL' ℝ : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ).toContinuousLinearMap).comp
      (e.symm.toContinuousLinearMap.restrictScalars ℝ))

theorem entropyFlowHilbertStar_apply {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Matrix n n ℂ) :
    entropyFlowHilbertStar n (gaussianVectorizeEquiv n Y)=gaussianVectorizeEquiv n Yᴴ := by
  simp [entropyFlowHilbertStar, Matrix.star_eq_conjTranspose]

/-- For any real structure J commuting with the generator, the true
solution of the skew ODE and its actual inverse commute with J. -/
theorem entropyFlow_commutes_real_map_both {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : E→L[ℝ]E) (T V : ℝ→(E→L[ℂ]E)) (hV0 : V 0=1)
    (hV : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt V (T s*V s) (Icc 0 1) s)
    (hUnit : ∀s∈Icc (0:ℝ) 1,star (V s)*V s=1 ∧ V s*star (V s)=1)
    (hSkew : ∀s∈Icc (0:ℝ) 1,star (T s)=-T s)
    (hJ : ∀s∈Icc (0:ℝ) 1,∀x,J (T s x)=T s (J x))
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (x : E) :
    J (V s x)=V s (J x) ∧ J (star (V s) x)=star (V s) (J x) := by
  have hProd (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (y : E) :
      star (V s) (V s y)=y ∧ V s (star (V s) y)=y :=
    ⟨congrArg (fun Z : E→L[ℂ]E=>Z y) (hUnit s hs).1,
      congrArg (fun Z : E→L[ℂ]E=>Z y) (hUnit s hs).2⟩
  have hForward (x : E) : J (V s x)=V s (J x) := by
    let F (s : ℝ) := star (V s) (J (V s x))
    let R : (E→L[ℂ]E)→L[ℝ](E→L[ℝ]E) := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
    have hd (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
        HasDerivWithinAt F 0 (Icc 0 1) s := by
      have hYn := (R.hasFDerivAt.comp_hasDerivWithinAt s (hV s hs)).clm_apply
        (hasDerivWithinAt_const s (Icc (0:ℝ) 1) x)
      have hY : HasDerivWithinAt (fun u=>V u x) (T s (V s x)) (Icc 0 1) s := by
        change HasDerivWithinAt (fun u=>V u x) (T s (V s x)+V s 0) (Icc 0 1) s at hYn
        simpa only [map_zero,add_zero] using hYn
      have hJY := J.hasFDerivAt.comp_hasDerivWithinAt s hY
      have h := (R.hasFDerivAt.comp_hasDerivWithinAt s (hV s hs).star).clm_apply hJY
      change HasDerivWithinAt F
        (star (T s*V s) (J (V s x))+star (V s) (J (T s (V s x)))) (Icc 0 1) s at h
      have he : star (T s*V s) (J (V s x))+star (V s) (J (T s (V s x)))=0 := by
        rw [star_mul,hSkew s hs,hJ s hs]
        change star (V s) (-(T s (J (V s x))))+star (V s) (T s (J (V s x)))=0
        rw [map_neg,neg_add_cancel]
      rwa [he] at h
    have hc : ContinuousOn F (Icc (0:ℝ) 1) := fun t ht=>(hd t ht).continuousWithinAt
    have hf := constant_of_has_deriv_right_zero hc (fun t ht=>
      (hd t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) s hs
    change star (V s) (J (V s x))=star (V 0) (J (V 0 x)) at hf
    rw [hV0,star_one] at hf
    change star (V s) (J (V s x))=J x at hf
    rw [←hf]
    exact ((hProd s hs (J (V s x))).2).symm
  refine ⟨hForward x,?_⟩
  have h := hForward (star (V s) x)
  rw [(hProd s hs x).2] at h
  rw [h,(hProd s hs _).1]

end TFIMCKG
