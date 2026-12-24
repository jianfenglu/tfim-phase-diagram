module
public import TFIMCKG.EntropyFlowRotationPrimitive

/-! Dimension-free physical norm and real-time cut for the exact
entropy-transport rotation. The integrals are in the matrix operator norm,
before forming the doubled-space commutator. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Interval
variable {n : Type*} [Fintype n] [DecidableEq n]

def entropyFlowRotationOrbitPrimitive (Q A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  ∫ u in (0:ℝ)..t, heisenbergTime Q A u - heisenbergTime Q A (-u)

private theorem entropyFlowRotationOrbit_continuous (Q A : Matrix n n ℂ) :
    Continuous (heisenbergTime Q A) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_heisenbergTime_cut Q A t).continuousAt

private theorem entropyFlowRotationOrbitPrimitive_continuous (Q A : Matrix n n ℂ) :
    Continuous (entropyFlowRotationOrbitPrimitive Q A) := by
  unfold entropyFlowRotationOrbitPrimitive
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_id
  exact ((entropyFlowRotationOrbit_continuous Q A).sub
    ((entropyFlowRotationOrbit_continuous Q A).comp continuous_neg)).comp continuous_snd

private theorem entropyFlowRotation_abs_le_of_mem_uIoc {u t : ℝ} (hu : u ∈ Ι (0:ℝ) t) :
    |u| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [uIoc_of_le ht] at hu
    rw [abs_of_nonneg hu.1.le,abs_of_nonneg ht]
    exact hu.2
  · rw [uIoc_of_ge ht] at hu
    rw [abs_of_nonpos hu.2,abs_of_nonpos ht]
    exact neg_le_neg hu.1.le

theorem entropyFlowRotationOrbitPrimitive_norm {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (t : ℝ) :
    ‖entropyFlowRotationOrbitPrimitive Q A t‖ ≤ (2*‖A‖)*|t| := by
  unfold entropyFlowRotationOrbitPrimitive
  simpa [mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=t) (C:=2*‖A‖)
      (fun u _ => (norm_sub_le _ _).trans_eq (by
        rw [norm_heisenbergTime_spectral Q A hQ,norm_heisenbergTime_spectral Q A hQ]
        ring)))

theorem entropyFlowRotationOrbitPrimitive_integrable {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) :
    Integrable (fun t => entropyFlowRotationWeight t • entropyFlowRotationOrbitPrimitive Q A t) := by
  refine ((entropyFlowRotationWeight_moment_integrable (κ:=0) (by positivity)).const_mul
    (2*‖A‖)).mono' (entropyFlowRotationWeight_continuous.smul
      (entropyFlowRotationOrbitPrimitive_continuous Q A)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (entropyFlowRotationWeight_nonneg t)]
  simpa [mul_comm,mul_left_comm,mul_assoc] using
    (mul_le_mul_of_nonneg_left (entropyFlowRotationOrbitPrimitive_norm hQ A t)
      (entropyFlowRotationWeight_nonneg t))

private theorem entropyFlowRotationOrbitPrimitive_eq_sum
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ) (t : ℝ) :
    entropyFlowRotationOrbitPrimitive Q A t =
      ∑ i, ∑ j, entropyFlowRotationPhasePrimitive (hQ.eigenvalues i-hQ.eigenvalues j) t •
        bohrEntry hQ A i j := by
  let ω (i j : n) := hQ.eigenvalues i-hQ.eigenvalues j
  let f (w u : ℝ) :=
    entropyFlowRotationPhase w u - entropyFlowRotationPhase (-w) u
  have he (u : ℝ) : heisenbergTime Q A u - heisenbergTime Q A (-u) =
      ∑ i, ∑ j, f (ω i j) u • bohrEntry hQ A i j := by
    simp only [heisenbergTime_eq_bohrMultiplier hQ,bohrMultiplier_eq_sum,
      ← Finset.sum_sub_distrib,← sub_smul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    congr 1
    unfold f ω entropyFlowRotationPhase
    push_cast
    congr 2; ring
  have hf (w : ℝ) : Continuous (f w) := by
    unfold f entropyFlowRotationPhase
    fun_prop
  unfold entropyFlowRotationOrbitPrimitive
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl; intro i _
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro j _
      rw [intervalIntegral.integral_smul_const]
      rfl
    · intro j _
      exact ((hf _).smul continuous_const).intervalIntegrable _ _
  · intro i _
    exact (continuous_finsetSum _ fun j _=> (hf _).smul continuous_const).intervalIntegrable _ _

/-- Oscillatory real-time representation for the physical entropy correction,
with the zero mode removed *inside* the primitive. -/
theorem entropyFlowRotation_eq_realTimePrimitive
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ) :
    entropyFlowRotation hQ A =
      (Complex.I/2) • ∫ t : ℝ, entropyFlowRotationWeight t •
        entropyFlowRotationOrbitPrimitive Q A t := by
  let ω (i j : n) := hQ.eigenvalues i-hQ.eigenvalues j
  let g (i j : n) (t : ℝ) := (entropyFlowRotationWeight t:ℂ)*
    entropyFlowRotationPhasePrimitive (ω i j) t
  let e (i j : n) := bohrEntry hQ A i j
  have hI (i j : n) : Integrable (fun t => g i j t • e i j) :=
    (entropyFlowRotationPhasePrimitive_integrable (ω i j)).smul_const _
  have he (t : ℝ) : entropyFlowRotationWeight t •
      entropyFlowRotationOrbitPrimitive Q A t = ∑ i, ∑ j, g i j t • e i j := by
    rw [entropyFlowRotationOrbitPrimitive_eq_sum hQ A]
    simp only [Finset.smul_sum,← Complex.coe_smul,smul_smul,g,e,ω]
  unfold entropyFlowRotation
  simp_rw [he]
  rw [bohrMultiplier_eq_sum,
    integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j)),
    Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finsetSum _ (fun j _=>hI i j),Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [integral_smul_const,smul_smul]
  exact congrArg (fun z : ℂ => z • e i j) (entropyFlowRotationFilter_eq_primitive (ω i j))

theorem entropyFlowRotation_cut_of_history
    {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (A B : Matrix n n ℂ) {b κ : ℝ} (hb : 0 ≤ b) (hκ0 : 0 ≤ κ) (hκ : κ < 4*Real.pi)
    (ht : ∀ u, ‖heisenbergTime Q A u-heisenbergTime R B u‖ ≤ b*Real.exp (κ*|u|)) :
    ‖entropyFlowRotation hQ A-entropyFlowRotation hR B‖ ≤
      b*entropyFlowRotationMoment κ := by
  let F (t : ℝ) := entropyFlowRotationWeight t • entropyFlowRotationOrbitPrimitive Q A t
  let G (t : ℝ) := entropyFlowRotationWeight t • entropyFlowRotationOrbitPrimitive R B t
  have hF : Integrable F := entropyFlowRotationOrbitPrimitive_integrable hQ A
  have hG : Integrable G := entropyFlowRotationOrbitPrimitive_integrable hR B
  have hPa (t : ℝ) : ‖entropyFlowRotationOrbitPrimitive Q A t -
      entropyFlowRotationOrbitPrimitive R B t‖ ≤ (2*(b*Real.exp (κ*|t|)))*|t| := by
    let d (u : ℝ) := heisenbergTime Q A u-heisenbergTime R B u
    have hcQ : Continuous (fun u : ℝ => heisenbergTime Q A u-heisenbergTime Q A (-u)) :=
      (entropyFlowRotationOrbit_continuous Q A).sub
        ((entropyFlowRotationOrbit_continuous Q A).comp continuous_neg)
    have hcR : Continuous (fun u : ℝ => heisenbergTime R B u-heisenbergTime R B (-u)) :=
      (entropyFlowRotationOrbit_continuous R B).sub
        ((entropyFlowRotationOrbit_continuous R B).comp continuous_neg)
    have hrew (u : ℝ) :
        (heisenbergTime Q A u-heisenbergTime Q A (-u)) -
          (heisenbergTime R B u-heisenbergTime R B (-u)) = d u-d (-u) := by
      unfold d
      abel
    have hbound (u : ℝ) (hu : u ∈ Ι (0:ℝ) t) :
        ‖d u-d (-u)‖ ≤ 2*(b*Real.exp (κ*|t|)) := by
      have hh1 : ‖d u‖ ≤ b*Real.exp (κ*|t|) := (ht u).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (entropyFlowRotation_abs_le_of_mem_uIoc hu) hκ0)) hb)
      have hh2 : ‖d (-u)‖ ≤ b*Real.exp (κ*|t|) := (ht (-u)).trans (by
        rw [abs_neg]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (entropyFlowRotation_abs_le_of_mem_uIoc hu) hκ0)) hb)
      exact (norm_sub_le _ _).trans ((add_le_add hh1 hh2).trans_eq (by ring))
    unfold entropyFlowRotationOrbitPrimitive
    rw [← intervalIntegral.integral_sub (hcQ.intervalIntegrable _ _) (hcR.intervalIntegrable _ _)]
    simp_rw [hrew]
    simpa [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [entropyFlowRotation_eq_realTimePrimitive hQ A,entropyFlowRotation_eq_realTimePrimitive hR B]
  change ‖(Complex.I/2) • (∫ t, F t)-(Complex.I/2) • (∫ t, G t)‖ ≤ _
  rw [← smul_sub,← integral_sub hF hG,norm_smul,norm_div,Complex.norm_I,Complex.norm_ofNat]
  have hi : ‖∫ t, F t-G t‖ ≤ (2*b)*entropyFlowRotationMoment κ := by
    apply (norm_integral_le_integral_norm _).trans
    rw [entropyFlowRotationMoment,← integral_const_mul]
    apply integral_mono (hF.sub hG).norm
      ((entropyFlowRotationWeight_moment_integrable hκ).const_mul _)
    intro t
    change ‖F t-G t‖ ≤ (2*b)*(entropyFlowRotationWeight t* |t| *Real.exp (κ*|t|))
    unfold F G
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (entropyFlowRotationWeight_nonneg t)]
    exact (mul_le_mul_of_nonneg_left (hPa t) (entropyFlowRotationWeight_nonneg t)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hi (by norm_num)).trans_eq (by ring)

theorem entropyFlowRotation_norm_le {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) : ‖entropyFlowRotation hQ A‖ ≤ ‖A‖*entropyFlowRotationMoment 0 := by
  have hzero (u : ℝ) : heisenbergTime Q (0:Matrix n n ℂ) u = 0 := by simp [heisenbergTime]
  have hrzero : entropyFlowRotation hQ (0:Matrix n n ℂ)=0 := by
    simp [entropyFlowRotation,bohrMultiplier_eq_sum,bohrEntry]
  have h := entropyFlowRotation_cut_of_history hQ hQ A 0
    (norm_nonneg A) (by norm_num : (0:ℝ)≤0) (by positivity : (0:ℝ)<4*Real.pi)
    (fun u => by rw [hzero,sub_zero,norm_heisenbergTime_spectral Q A hQ]; simp)
  simpa only [hrzero,sub_zero] using h

/-- A capped Lieb--Robinson history gives exponential locality for the actual
rotation used by `V`. No small-frequency truncation and no assumption on
the norm of the extensive Hamiltonian appear. -/
theorem entropyFlowRotation_cut_of_capped_history
    {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (A B : Matrix n n ℂ) {x b ν θ : ℝ}
    (hb : 0 ≤ b) (hν : 0 ≤ ν) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hκ : θ*ν < 4*Real.pi)
    (ht : ∀ u, ‖heisenbergTime Q A u-heisenbergTime R B u‖ ≤
      b*min 1 (Real.exp (-x+ν*|u|))) :
    ‖entropyFlowRotation hQ A-entropyFlowRotation hR B‖ ≤
      b*Real.exp (-θ*x)*entropyFlowRotationMoment (θ*ν) := by
  apply entropyFlowRotation_cut_of_history hQ hR A B (by positivity) (mul_nonneg hθ hν) hκ
  intro u
  let w := -x+ν*|u|
  have hm : min 1 (Real.exp w) ≤ Real.exp (θ*w) := by
    by_cases h : 0 ≤ w
    · exact (min_le_left _ _).trans (Real.one_le_exp_iff.mpr (mul_nonneg hθ h))
    · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hθ') (neg_nonneg.mpr (le_of_not_ge h))]))
  exact (ht u).trans ((mul_le_mul_of_nonneg_left hm hb).trans_eq (by
    rw [mul_assoc,← Real.exp_add]
    congr 2
    unfold w
    ring))

end TFIMCKG
