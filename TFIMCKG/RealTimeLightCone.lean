module

public import TFIMCKG.RealTimeCut
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Finite-interaction real-time commutator propagation

We compare the evolution of the *source* observable with its evolution after
deleting all interaction terms that do not commute with a given probe. This
gives the usual coupled Volterra inequality directly by a static-generator
Duhamel formula, avoiding a separate time-dependent evolution construction. -/

@[expose] public noncomputable section

namespace TFIMCKG
open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Interval

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The (unnormalized) commutator size of a fixed probe against an evolved source. -/
def lightConeComm (H A B : Matrix n n ℂ) (t : ℝ) : ℝ :=
  ‖A * heisenbergTime H B t - heisenbergTime H B t * A‖

theorem continuous_lightConeComm (H A B : Matrix n n ℂ) : Continuous (lightConeComm H A B) := by
  have hc : Continuous (heisenbergTime H B) := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_heisenbergTime_cut H B t).continuousAt
  exact ((continuous_const.mul hc).sub (hc.mul continuous_const)).norm

private theorem norm_comm_sub_le (A X Y : Matrix n n ℂ) :
    ‖A*X-X*A‖ ≤ ‖A*Y-Y*A‖ + (2*‖A‖)*‖X-Y‖ := by
  have he : A*X-X*A = (A*Y-Y*A) + (A*(X-Y) - (X-Y)*A) := by noncomm_ring
  calc
    _ = _ := congrArg norm he
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (norm_sub_le _ _)
    _ ≤ _ := add_le_add le_rfl (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = _ := by ring

private theorem fixed_commutator_norm {H A : Matrix n n ℂ} (hH : H.IsHermitian)
    (hA : Commute A H) (B : Matrix n n ℂ) (t : ℝ) :
    lightConeComm H A B t = ‖A*B-B*A‖ := by
  let U := NormedSpace.exp ((Complex.I * (t : ℂ)) • H)
  let V := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)
  have hU : Commute A U := (hA.smul_right _).exp_right
  have hV : Commute A V := (hA.smul_right _).exp_right
  have he : A*(U*B*V) - (U*B*V)*A = U*(A*B-B*A)*V := by
    calc
      _ = A*U*(B*V) - U*B*(V*A) := by simp only [mul_assoc]
      _ = _ := by rw [hU.eq, ← hV.eq]; noncomm_ring
  unfold lightConeComm
  change ‖A*(U*B*V) - (U*B*V)*A‖ = _
  rw [he]
  exact norm_heisenbergTime_spectral H _ hH t

/-- The Volterra step. `N` can contain exactly those terms whose support
intersects the support of the probe. The complement must commute with the probe
and be Hermitian. No norm, volume or cardinality of the complement is charged. -/
theorem lightConeComm_volterra {ι : Type*} (H G A B : Matrix n n ℂ)
    (N : Finset ι) (D : ι → Matrix n n ℂ) (hG : G.IsHermitian)
    (hAG : Commute A G) (hdecomp : H-G = ∑ j ∈ N, D j)
    {t : ℝ} (ht : 0 ≤ t) :
    lightConeComm H A B t ≤ ‖A*B-B*A‖ +
      (2*‖A‖)*(∫ s in (0:ℝ)..t, ∑ j ∈ N, lightConeComm H (D j) B s) := by
  have hcut := norm_realTimeCut_sub_le_integral G H B hG ht
    (fun s => ∑ j ∈ N, lightConeComm H (D j) B s)
    ((continuous_finsetSum N fun j _ => continuous_lightConeComm H (D j) B).intervalIntegrable 0 t)
    (fun s _ => by
      rw [hdecomp, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact norm_sum_le _ _)
  rw [norm_sub_rev] at hcut
  calc
    _ ≤ lightConeComm G A B t + (2*‖A‖) * ‖heisenbergTime H B t - heisenbergTime G B t‖ :=
      norm_comm_sub_le _ _ _
    _ ≤ _ := by
      rw [fixed_commutator_norm hG hAG]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcut (by positivity))

/-- Integral Grönwall bound, used on the weighted sum of interaction commutators. -/
theorem lightCone_gronwall {W : ℝ → ℝ} (hc : Continuous W) (hp : ∀ t, 0 ≤ W t)
    {v : ℝ} (hv : 0 ≤ v) (hW : ∀ t, 0 ≤ t → W t ≤ W 0 + v * ∫ s in (0:ℝ)..t, W s)
    {T : ℝ} (hT : 0 ≤ T) : W T ≤ W 0 * Real.exp (v*T) := by
  let F := fun t : ℝ => W 0 + v * ∫ s in (0:ℝ)..t, W s
  have hF (s : ℝ) : HasDerivAt F (v*W s) s := by
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    exact (hd.const_mul v).const_add (W 0)
  have hFp (s : ℝ) (hs : 0 ≤ s) : 0 ≤ F s := (hp s).trans (hW s hs)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := 0) (b := T) (K := v) (ε := 0) (δ := W 0) (f := F) (f' := fun s => v*W s)
    ((continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt).continuousOn)
    (fun s _ => (hF s).hasDerivWithinAt)
    (by simp [F, Real.norm_eq_abs, abs_of_nonneg (hp 0)])
    (fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv (hp s)),
        Real.norm_eq_abs, abs_of_nonneg (hFp s hs.1), add_zero]
      exact mul_le_mul_of_nonneg_left (hW s hs.1) hv) T (right_mem_Icc.mpr hT)
  rw [gronwallBound_ε0, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hFp _ hT)] at h
  exact (hW T hT).trans h

private theorem lightCone_sum_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → Finset ι) (a c : ι → ℝ) :
    (∑ i, a i * ∑ j ∈ N i, c j) =
      ∑ j, (∑ i, if j ∈ N i then a i else 0) * c j := by
  classical
  calc
    _ = ∑ i, ∑ j, (if j ∈ N i then a i else 0) * c j := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]

/-- A weighted finite interaction graph bound, with no factor depending on its
number of vertices. The maximum weighted column sum `v` is the only velocity.
Under exponential distance weights it is a Lieb–Robinson estimate with an
explicit, non-asymptotic light cone. `G i` omits the neighbors of probe `D i`. -/
theorem lightConeComm_weighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H B : Matrix n n ℂ) (D G : ι → Matrix n n ℂ) (N : ι → Finset ι)
    (hG : ∀ i, (G i).IsHermitian) (hcomm : ∀ i, Commute (D i) (G i))
    (hsplit : ∀ i, H-G i = ∑ j ∈ N i, D j)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (v : ℝ) (hv : 0 ≤ v)
    (hcol : ∀ j, (∑ i, if j ∈ N i then w i * (2*‖D i‖) else 0) ≤ v*w j)
    {T : ℝ} (hT : 0 ≤ T) :
    (∑ i, w i * lightConeComm H (D i) B T) ≤
      (∑ i, w i * ‖D i * B - B * D i‖) * Real.exp (v*T) := by
  classical
  let c := fun i s => lightConeComm H (D i) B s
  let W := fun s => ∑ i, w i * c i s
  have hc (i : ι) : Continuous (c i) := continuous_lightConeComm _ _ _
  have hc0 (i : ι) : c i 0 = ‖D i * B - B * D i‖ := by simp [c, lightConeComm]
  have hcpos (i : ι) (s : ℝ) : 0 ≤ c i s := norm_nonneg _
  have hW : Continuous W := continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)
  have hp (s : ℝ) : 0 ≤ W s := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hcpos i s)
  let q := fun i => w i * (2*‖D i‖)
  let V := fun s => ∑ i, q i * ∑ j ∈ N i, c j s
  have hU (i : ι) : Continuous (fun s => ∑ j ∈ N i, c j s) :=
    continuous_finsetSum (N i) fun j _ => hc j
  have hV : Continuous V := continuous_finsetSum _ fun i _ => continuous_const.mul (hU i)
  have hVW (s : ℝ) : V s ≤ v * W s := by
    change (∑ i, q i * ∑ j ∈ N i, c j s) ≤ _
    rw [lightCone_sum_flip N q (fun j => c j s)]
    calc
      _ ≤ ∑ j, (v*w j)*c j s := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hcol j) (hcpos j s)
      _ = _ := by simp [W, Finset.mul_sum, mul_assoc]
  have hrec (s : ℝ) (hs : 0 ≤ s) : W s ≤ W 0 + v*∫ u in (0:ℝ)..s, W u := by
    have hsmall (i : ι) : w i * c i s ≤ w i * c i 0 +
        q i * ∫ u in (0:ℝ)..s, ∑ j ∈ N i, c j u := by
      have h := mul_le_mul_of_nonneg_left
        (lightConeComm_volterra H (G i) (D i) B (N i) D (hG i) (hcomm i) (hsplit i) hs) (hw i)
      simpa only [hc0, q, mul_add, ← mul_assoc, c] using h
    calc
      _ ≤ ∑ i, (w i * c i 0 + q i * ∫ u in (0:ℝ)..s, ∑ j ∈ N i, c j u) :=
        Finset.sum_le_sum fun i _ => hsmall i
      _ = W 0 + ∫ u in (0:ℝ)..s, V u := by
        simp only [W, V, Finset.sum_add_distrib]
        rw [intervalIntegral.integral_finsetSum (f := fun i u => q i * ∑ j ∈ N i, c j u) (s := Finset.univ) (fun i _ =>
          (continuous_const.mul (hU i) : Continuous (fun u => q i * ∑ j ∈ N i, c j u)).intervalIntegrable _ _)]
        simp only [intervalIntegral.integral_const_mul]
      _ ≤ W 0 + ∫ u in (0:ℝ)..s, v * W u := by
        apply add_le_add le_rfl
        exact intervalIntegral.integral_mono_on hs (hV.intervalIntegrable _ _)
          ((continuous_const.mul hW).intervalIntegrable _ _) (fun u _ => hVW u)
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have h := lightCone_gronwall hW hp hv hrec hT
  simpa only [W, hc0] using h

end TFIMCKG
