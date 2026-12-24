module
public import TFIMCKG.ExteriorTiltedStepGronwall
public import TFIMCKG.ExteriorTiltedScreenLipschitz

/-! Actual nonunitary reinstatement B for a short frozen perturbation.
Operator Grönwall pays the generator only through the size of E and
[D,B] only through [D,S], not through the norm of the exterior field. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Topology NNReal
variable {v : Type*} [Fintype v] [DecidableEq v] [Nonempty v]

private theorem exterior_tilt_reinstate_norm_ode
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f df : ℝ→W) (d k ε : ℝ)
    (hD : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt f (df s) (Icc (0:ℝ) 1) s)
    (h0 : ‖f 0‖≤d) (h : ∀s∈Icc (0:ℝ) 1,‖df s‖≤k*‖f s‖+ε) :
    ∀s∈Icc (0:ℝ) 1,‖f s‖≤gronwallBound d k ε s := by
  intro s hs
  simpa only [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs=>(hD s hs).continuousWithinAt)
    (fun s hs=>(hD s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    h0 (fun s hs=>h s (mem_Icc_of_Ico hs)) s hs

theorem exterior_tilt_nonunitary_restoration
    (S : ℝ→ExteriorTiltPathOp v) (D : ExteriorTiltPathOp v)
    (Ω : ℝ→EuclideanSpace ℂ v) (m δ : ℝ) (hm : 0≤m) (hδ : 0≤δ)
    (hS : ContinuousOn S (Icc (0:ℝ) 1))
    (hSm : ∀s∈Icc (0:ℝ) 1, ‖S s‖≤m)
    (hComm : ∀s∈Icc (0:ℝ) 1, ‖D*S s-S s*D‖≤m*δ)
    (hΩ : ∀s∈Icc (0:ℝ) 1,
      HasDerivWithinAt Ω (S s (Ω s)) (Icc (0:ℝ) 1) s) :
    ∃ B : ℝ→ExteriorTiltPathOp v, B 0=1 ∧ ∀s∈Icc (0:ℝ) 1,
      HasDerivWithinAt B (S s*B s) (Icc (0:ℝ) 1) s ∧
      B s (Ω 0)=Ω s ∧ ‖B s-1‖≤m*Real.exp m ∧
      ‖D*B s-B s*D‖≤(m*Real.exp (2*m))*δ := by
  let A := ExteriorTiltPathOp v
  let p := projIcc (0:ℝ) 1 (by norm_num)
  let S' := fun t=>S (p t)
  have hS' : Continuous S' := hS.domRestrict.comp continuous_projIcc
  have hSm' (t : ℝ) : ‖S' t‖≤(⟨m,hm⟩:ℝ≥0) := hSm (p t) (p t).property
  have hEq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : S' t=S t := by
    unfold S' p
    rw [projIcc_of_mem _ ht]
  obtain ⟨B,hB0,hB'⟩ := transportFlow_exists_unit_interval S' hS' ⟨m,hm⟩ hSm'
  have hB (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivWithinAt B (S s*B s) (Icc (0:ℝ) 1) s := by
    simpa only [hEq s hs] using hB' s hs
  have hBn (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖B s‖≤Real.exp m := by
    have hn := exterior_tilt_reinstate_norm_ode B (fun u=>S u*B u) 1 m 0 hB
      (by rw [hB0]; exact ContinuousLinearMap.norm_id_le)
      (fun u hu=>by simpa only [add_zero] using
        (norm_mul_le (S u) (B u)).trans (mul_le_mul_of_nonneg_right (hSm u hu) (norm_nonneg _))) s hs
    rw [gronwallBound_ε0,one_mul] at hn
    exact hn.trans (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hs.2)]))
  have hNear (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖B s-1‖≤m*Real.exp m := by
    have hn := exterior_tilt_reinstate_norm_ode (fun u=>B u-1) (fun u=>S u*B u)
      0 0 (m*Real.exp m) (fun u hu=>(hB u hu).sub_const 1) (by simp [hB0])
      (by
        intro u hu
        have hb := (norm_mul_le (S u) (B u)).trans
          (mul_le_mul (hSm u hu) (hBn u hu) (norm_nonneg _) hm)
        simpa using hb) s hs
    simp only [gronwallBound_K0,zero_add] at hn
    exact hn.trans (mul_le_of_le_one_right (by positivity) hs.2)
  let C := fun u=>D*B u-B u*D
  have hC (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      HasDerivWithinAt C (S u*C u+(D*S u-S u*D)*B u) (Icc (0:ℝ) 1) u := by
    have h := ((hB u hu).const_mul D).sub ((hB u hu).mul_const D)
    convert h using 1
    unfold C
    simp only [mul_sub,sub_mul,mul_assoc]
    abel
  have hCn (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖C s‖≤(m*Real.exp (2*m))*δ := by
    have hb (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
        ‖S u*C u+(D*S u-S u*D)*B u‖≤m*‖C u‖+(m*δ)*Real.exp m := by
      apply (norm_add_le ..).trans
      exact add_le_add ((norm_mul_le ..).trans
          (mul_le_mul_of_nonneg_right (hSm u hu) (norm_nonneg _)))
        ((norm_mul_le ..).trans (mul_le_mul (hComm u hu) (hBn u hu)
          (norm_nonneg _) (mul_nonneg hm hδ)))
    have hn := exterior_tilt_reinstate_norm_ode C (fun u=>S u*C u+(D*S u-S u*D)*B u)
      0 m ((m*δ)*Real.exp m) hC (by simp [C,hB0]) hb s hs
    apply (hn.trans (exterior_tilt_gronwall_linear_bound 0 m _ s hm (by positivity) hs.1)).trans
    have hms : m*s≤m := mul_le_of_le_one_right hm hs.2
    have he : Real.exp (m*s)≤Real.exp m := Real.exp_le_exp.mpr hms
    have hpre : (0+(m*δ*Real.exp m)*s)*Real.exp (m*s)≤
        ((m*δ)*Real.exp m)*Real.exp m := by
      apply mul_le_mul _ he (Real.exp_pos _).le (by positivity)
      rw [zero_add]
      exact mul_le_of_le_one_right (by positivity) hs.2
    apply hpre.trans_eq
    rw [mul_assoc (m*δ),←Real.exp_add]
    rw [show m+m=2*m by ring]
    ring
  let f (u : ℝ) := Ω u-B u (Ω 0)
  have hD (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      HasDerivWithinAt f (S u (f u)) (Icc (0:ℝ) 1) u := by
    let E : A→L[ℝ](EuclideanSpace ℂ v→L[ℝ]EuclideanSpace ℂ v) :=
      ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ
    have he := (E.hasFDerivAt.comp_hasDerivWithinAt u (hB u hu)).clm_apply
      (hasDerivWithinAt_const u (Icc (0:ℝ) 1) (Ω 0))
    change HasDerivWithinAt (fun t=>B t (Ω 0))
      ((S u*B u) (Ω 0)+B u 0) (Icc (0:ℝ) 1) u at he
    rw [map_zero,add_zero] at he
    have hh := (hΩ u hu).sub he
    change HasDerivWithinAt (Ω-(fun t=>B t (Ω 0))) (S u (Ω u-B u (Ω 0))) (Icc (0:ℝ) 1) u
    simpa only [map_sub,mul_apply_eq_comp] using hh
  refine ⟨B,hB0,fun s hs=>⟨hB s hs,?_,hNear s hs,hCn s hs⟩⟩
  have hn := exterior_tilt_reinstate_norm_ode f (fun u=>S u (f u))
    0 m 0 hD (by simp [f,hB0])
    (by
      intro u hu
      have h := ((S u).le_opNorm (f u)).trans
        (mul_le_mul_of_nonneg_right (hSm u hu) (norm_nonneg _))
      simpa only [add_zero] using h) s hs
  rw [gronwallBound_ε0_δ0] at hn
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))).symm

end TFIMCKG
