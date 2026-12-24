module
public import TFIMCKG.ExteriorUnitaryPathEndpoint
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The modulus bound in A Proposition 6.4, applied to an actual finite
norm differentiable Hilbert-space path. One must first remove the inner
skew transport. Bounding its norm by the total number of volume sites
would lose the required volume independent result. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Topology
variable {v : Type*} [Fintype v] [DecidableEq v] [Nonempty v]
abbrev ExteriorTiltPathOp (v : Type*) [Fintype v] :=
  EuclideanSpace ℂ v →L[ℂ] EuclideanSpace ℂ v

theorem exterior_tilt_norm_of_unitary_apply (W : ExteriorTiltPathOp v) (z : EuclideanSpace ℂ v)
    (hW : star W*W=1) : ‖W z‖=‖z‖ := by
  have he : inner ℂ (W z) (W z)=inner ℂ z z := by
    rw [←ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ z ((star W*W) z)=_
    rw [hW]
    rfl
  have hn := congrArg Complex.re he
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hn
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast hn)

theorem exterior_tilt_gronwall_linear_bound (δ K ε u : ℝ)
    (hK : 0≤K) (hε : 0≤ε) (hu : 0≤u) :
    gronwallBound δ K ε u ≤ (δ+ε*u)*Real.exp (K*u) := by
  by_cases hz : K=0
  · simp [hz,gronwallBound_K0]
  have hkp : 0<K := lt_of_le_of_ne hK (Ne.symm hz)
  have ha : Real.exp (K*u)-1≤(K*u)*Real.exp (K*u) := by
    have h := Real.add_one_le_exp (-(K*u))
    rw [Real.exp_neg] at h
    have hp := mul_le_mul_of_nonneg_right h (Real.exp_pos (K*u)).le
    have hcancel : (Real.exp (K*u))⁻¹*Real.exp (K*u)=1 :=
      inv_mul_cancel₀ (Real.exp_ne_zero _)
    rw [hcancel] at hp
    linarith only [hp]
  rw [gronwallBound_of_K_ne_0 hz,add_mul]
  apply add_le_add le_rfl
  have hn := mul_le_mul_of_nonneg_left ha (div_nonneg hε hK)
  convert hn using 1 <;> field_simp [hz] <;> ring

/-- Skew cancellation via a genuine auxiliary unitary. The endpoint bound
depends only on the multiplicative remainder B and additive remainder ε,
not on the skew source G. All data refer to the scaled clock on [0,1]. -/
theorem exterior_tilt_skew_step_bound
    (z r : ℝ→EuclideanSpace ℂ v) (G : ℝ→ExteriorTiltPathOp v)
    (δ B ε : ℝ) (hB : 0≤B) (hε : 0≤ε)
    (hG : ContinuousOn G (Icc (0:ℝ) 1))
    (hGs : ∀s∈Icc (0:ℝ) 1,star (G s)=-G s)
    (hzd : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt z (G s (z s)+r s) (Icc (0:ℝ) 1) s)
    (h0 : ‖z 0‖≤δ)
    (hr : ∀s∈Icc (0:ℝ) 1,‖r s‖≤B*‖z s‖+ε) :
    ∀s∈Icc (0:ℝ) 1, ‖z s‖≤(δ+ε*s)*Real.exp (B*s) := by
  let V := EuclideanSpace ℂ v
  let A := ExteriorTiltPathOp v
  obtain ⟨W,hW0,hW⟩ := exterior_skew_flow_tracks_vector G (fun _=>0)
    hG hGs (fun s _=>by simpa using (hasDerivWithinAt_const s (Icc (0:ℝ) 1) (0:V)))
  let f s := star (W s) (z s)
  let f' s := star (W s) (r s)
  have hf (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivWithinAt f (f' s) (Icc (0:ℝ) 1) s := by
    have hu := ((hW s hs).1).star
    let E : A→L[ℝ](V→L[ℝ]V) := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
    have hd := (E.hasFDerivAt.comp_hasDerivWithinAt s hu).clm_apply (hzd s hs)
    change HasDerivWithinAt f
      (star (G s*W s) (z s)+star (W s) (G s (z s)+r s)) (Icc (0:ℝ) 1) s at hd
    have he : star (G s*W s) (z s)+star (W s) (G s (z s)+r s)=f' s := by
      rw [star_mul,hGs s hs]
      change star (W s) (-(G s (z s)))+star (W s) (G s (z s)+r s)=_
      rw [map_neg,map_add]
      unfold f'
      abel
    rwa [he] at hd
  have hn (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (y : V) : ‖star (W s) y‖=‖y‖ := by
    apply exterior_tilt_norm_of_unitary_apply
    rw [star_star]
    exact (hW s hs).2.2.1
  have hf0 : ‖f 0‖≤δ := by
    change ‖star (W 0) (z 0)‖≤δ
    rw [hn 0 (by constructor <;> norm_num)]
    exact h0
  have hb (s : ℝ) (hs : s∈Ico (0:ℝ) 1) : ‖f' s‖≤B*‖f s‖+ε := by
    unfold f' f
    rw [hn s (mem_Icc_of_Ico hs),hn s (mem_Icc_of_Ico hs)]
    exact hr s (mem_Icc_of_Ico hs)
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs=>(hf s hs).continuousWithinAt)
    (fun s hs=>(hf s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    hf0 hb
  intro s hs
  have hh := hgr s hs
  dsimp only [f] at hh
  rw [hn s hs,sub_zero] at hh
  exact hh.trans (exterior_tilt_gronwall_linear_bound δ B ε s hB hε hs.1)

end TFIMCKG
