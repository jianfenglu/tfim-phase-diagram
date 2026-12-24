module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TFIMCKG.TransportLocalFlow
public import Mathlib.Topology.Order.ProjIcc

/-! Tracking an actual Hilbert-space Gibbs vector with a finite-dimensional
time-dependent skew flow on the closed interpolation interval. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Topology NNReal

open scoped Matrix Matrix.Norms.L2Operator

theorem exterior_skew_flow_tracks_vector {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (T : ℝ→(EuclideanSpace ℂ n→L[ℂ]EuclideanSpace ℂ n))
    (Ω : ℝ→EuclideanSpace ℂ n) (hT : ContinuousOn T (Icc 0 1))
    (hTs : ∀s∈Icc (0:ℝ) 1,star (T s)=-T s)
    (hΩ : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt Ω (T s (Ω s)) (Icc 0 1) s) :
    ∃ U : ℝ→(EuclideanSpace ℂ n→L[ℂ]EuclideanSpace ℂ n), U 0=1 ∧ ∀s∈Icc (0:ℝ) 1,
      HasDerivWithinAt U (T s*U s) (Icc 0 1) s ∧
      star (U s)*U s=1 ∧ U s*star (U s)=1 ∧ U s (Ω 0)=Ω s := by
  let V := EuclideanSpace ℂ n
  let A := V→L[ℂ]V
  let M := Matrix n n ℂ
  let e : M ≃⋆ₐ[ℂ] A := Matrix.toEuclideanCLM
  let elo : M→L[ℂ]A := e.toAlgEquiv.toLinearMap.toContinuousLinearMap
  let eil : A→L[ℂ]M := e.symm.toAlgEquiv.toLinearMap.toContinuousLinearMap
  let p := projIcc (0:ℝ) 1 (by norm_num)
  let T' s := eil (T (p s))
  have hT' : Continuous T' := eil.continuous.comp (hT.domRestrict.comp continuous_projIcc)
  have hB : BddAbove ((fun s=>‖eil (T s)‖) '' Icc (0:ℝ) 1) :=
    isCompact_Icc.bddAbove_image (eil.continuous.comp_continuousOn hT).norm
  obtain ⟨d,hd⟩ := hB
  let K : ℝ≥0 := ⟨max d 0,le_max_right ..⟩
  have hK (s : ℝ) : ‖T' s‖≤K := (hd ⟨p s,(p s).property,rfl⟩).trans (le_max_left ..)
  have hEq (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : T' s=e.symm (T s) := by
    unfold T' p
    rw [projIcc_of_mem _ hs]
    rfl
  have hTs' (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (T' s)ᴴ=-T' s := by
    rw [hEq s hs]
    change star (e.symm (T s))=-e.symm (T s)
    rw [←map_star,hTs s hs,map_neg]
  obtain ⟨W,hW0,hW⟩ := transportFlow_matrix_unitary_exists T' hT' K hK hTs'
  let U s := elo (W s)
  have hU0 : U 0=1 := by change e (W 0)=1; rw [hW0,map_one]
  have hU (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivWithinAt U (T s*U s) (Icc 0 1) s := by
    have h := ((elo.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hW s hs).1)
    change HasDerivWithinAt U (e (T' s*W s)) (Icc 0 1) s at h
    rw [map_mul,hEq s hs,e.apply_symm_apply] at h
    exact h
  have hUnity (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : star (U s)*U s=1 ∧ U s*star (U s)=1 := by
    change star (e (W s))*e (W s)=1 ∧ e (W s)*star (e (W s))=1
    rw [←map_star,←map_mul,←map_mul]
    change e ((W s)ᴴ*W s)=1 ∧ e (W s*(W s)ᴴ)=1
    rw [(hW s hs).2.1,(hW s hs).2.2,map_one]
    exact ⟨rfl,rfl⟩
  set F : ℝ→V := fun s=>star (U s) (Ω s)
  have hF (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivWithinAt F 0 (Icc 0 1) s := by
    have hu := (hU s hs).star
    let R : (V→L[ℂ]V)→L[ℝ](V→L[ℝ]V) :=
      ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
    have h' := (R.hasFDerivAt.comp_hasDerivWithinAt s hu).clm_apply (hΩ s hs)
    have he : star (T s*U s) (Ω s)+star (U s) (T s (Ω s))=0 := by
      rw [star_mul,hTs s hs]
      change (star (U s)) (-(T s (Ω s)))+(star (U s)) (T s (Ω s))=0
      rw [map_neg]
      exact neg_add_cancel _
    change HasDerivWithinAt F
      (star (T s*U s) (Ω s)+star (U s) (T s (Ω s))) (Icc 0 1) s at h'
    rwa [he] at h'
  have hFc : ContinuousOn F (Icc 0 1) := fun s hs=>(hF s hs).continuousWithinAt
  refine ⟨U,hU0,fun s hs=>⟨hU s hs,(hUnity s hs).1,(hUnity s hs).2,?_⟩⟩
  have hf := constant_of_has_deriv_right_zero hFc (fun t ht=>
    (hF t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) s hs
  change star (U s) (Ω s)=star (U 0) (Ω 0) at hf
  rw [hU0,star_one] at hf
  change star (U s) (Ω s)=Ω 0 at hf
  rw [←hf]
  exact congrArg (fun Z : A=>Z (Ω s)) (hUnity s hs).2

end TFIMCKG
