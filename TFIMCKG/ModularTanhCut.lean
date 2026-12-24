module
public import TFIMCKG.ModularTanhScreen
public import TFIMCKG.GaussianCutWeights
public import TFIMCKG.RealTimeLightCone

/-! Spatial cut transfer for the physical tanh modular transform.
The input is a real-time bound for the two *undressed* commutator histories. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator Interval BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

def sechExpMoment (κ : ℝ) := ∫ v : ℝ, gaussianParentTimeWeight v * Real.exp (κ*|v|)

private theorem msDecay {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ => Real.exp (-a * |v|)) := by
  have hp : IntegrableOn (fun v : ℝ => Real.exp (-a * |v|)) (Set.Ioi 0) := by
    apply (exp_neg_integrableOn_Ioi 0 ha).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [abs_of_nonneg (le_of_lt hv)]
  have hh := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := fun v : ℝ => Real.exp (-a * |v|))
    (s := Set.Ioi 0)
  have hn : IntegrableOn (fun v : ℝ => Real.exp (-a * |v|)) (Set.Iio 0) := by
    convert hh.mpr hp using 1
    · ext v
      simp
    · ext v
      simp
  simpa only [Set.Iio_union_Ici, integrableOn_univ] using
    hn.union ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hp)

private theorem moment_integrable {κ : ℝ} (hk : κ < 2*Real.pi) :
    Integrable (fun v : ℝ => gaussianParentTimeWeight v*Real.exp (κ*|v|)) := by
  have hw : Continuous gaussianParentTimeWeight := by
    unfold gaussianParentTimeWeight
    exact (Real.continuous_cosh.comp (by fun_prop)).inv₀ (fun _ => (Real.cosh_pos _).ne')
  apply ((msDecay (sub_pos.mpr hk)).const_mul 2).mono'
    ((hw.mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
  apply ae_of_all; intro v
  change ‖gaussianParentTimeWeight v*Real.exp (κ*|v|)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussianParentTimeWeight_pos _).le (Real.exp_pos _).le)]
  apply (mul_le_mul_of_nonneg_right (gaussianParentTimeWeight_le_abs _) (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add]; congr 2; ring

private theorem weightOrbitInt {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ) (s : ℝ) :
    Integrable (fun v : ℝ => gaussianParentTimeWeight v • heisenbergTime Q A (s*v)) := by
  have hc : Continuous (heisenbergTime Q A) := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_heisenbergTime_cut Q A t).continuousAt
  apply integrable_gaussianParentTimeWeight.smul_bdd ‖A‖
    ((hc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
  exact ae_of_all _ fun v => (norm_heisenbergTime_spectral Q A hQ (s*v)).le

private theorem screenOnce {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (A D : Matrix n n ℂ) {s κ b : ℝ} (hs : |s| ≤ 1) (hk0 : 0 ≤ κ) (hk : κ < 2*Real.pi)
    (hb : 0 ≤ b) (ht : ∀ u, ‖heisenbergTime Q A u-heisenbergTime R D u‖ ≤ b*Real.exp (κ*|u|)) :
    ‖modularSechScreen Q A s - modularSechScreen R D s‖ ≤ (2*sechExpMoment κ)*b := by
  let F (v : ℝ) := gaussianParentTimeWeight v • heisenbergTime Q A (s*v)
  let G (v : ℝ) := gaussianParentTimeWeight v • heisenbergTime R D (s*v)
  have hf : Integrable F := weightOrbitInt hQ A s
  have hg : Integrable G := weightOrbitInt hR D s
  have hi : ‖(∫ v : ℝ, F v) - ∫ v : ℝ, G v‖ ≤ (sechExpMoment κ)*b := by
    rw [← integral_sub hf hg]
    apply (norm_integral_le_integral_norm _).trans
    rw [sechExpMoment,← integral_mul_const]
    apply integral_mono (hf.sub hg).norm ((moment_integrable hk).mul_const b)
    intro v
    change ‖gaussianParentTimeWeight v • heisenbergTime Q A (s*v) - gaussianParentTimeWeight v • heisenbergTime R D (s*v)‖ ≤ (gaussianParentTimeWeight v*Real.exp (κ*|v|))*b
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (gaussianParentTimeWeight_pos _)]
    have hsu : |s*v| ≤ |v| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs
    have hh := (ht (s*v)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hsu hk0)) hb)
    exact (mul_le_mul_of_nonneg_left hh (gaussianParentTimeWeight_pos _).le).trans_eq (by ring)
  change ‖2 • (∫ v : ℝ, F v) - 2 • (∫ v : ℝ, G v)‖ ≤ _
  rw [← smul_sub,two_smul]
  exact (norm_add_le _ _).trans ((add_le_add hi hi).trans_eq (by ring))

private theorem scOrbitAdd {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ) (t v : ℝ) :
    heisenbergTime Q (heisenbergTime Q A v) t = heisenbergTime Q A (t+v) := by
  simp only [heisenbergTime_eq_bohrMultiplier hQ, bohrMultiplier_comp]
  congr 1; funext ω; rw [← Complex.exp_add]; push_cast; ring_nf

private theorem scOrbitComm {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ) (s t : ℝ) :
    heisenbergTime Q (modularSechScreen Q A s) t = modularSechScreen Q (heisenbergTime Q A t) s := by
  simp only [modularSechScreen_eq_bohr hQ,heisenbergTime_eq_bohrMultiplier hQ,bohrMultiplier_comp]
  congr 1; funext; ring

theorem modularDoubleSech_of_history {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (A D : Matrix n n ℂ) {s κ b : ℝ} (hs : |s| ≤ 1) (hk0 : 0 ≤ κ) (hk : κ < 2*Real.pi)
    (hb : 0 ≤ b) (ht : ∀ u, ‖heisenbergTime Q A u-heisenbergTime R D u‖ ≤ b*Real.exp (κ*|u|)) :
    ‖modularSechScreen Q (modularSechScreen Q A s) s - modularSechScreen R (modularSechScreen R D s) s‖ ≤
      (2*sechExpMoment κ)^2*b := by
  have hM : 0 ≤ sechExpMoment κ := integral_nonneg fun _ => mul_nonneg (gaussianParentTimeWeight_pos _).le (Real.exp_pos _).le
  have bound t : ‖heisenbergTime Q (modularSechScreen Q A s) t - heisenbergTime R (modularSechScreen R D s) t‖ ≤
      ((2*sechExpMoment κ)*b)*Real.exp (κ*|t|) := by
    rw [scOrbitComm hQ,scOrbitComm hR]
    have ht2 (v : ℝ) : ‖heisenbergTime Q (heisenbergTime Q A t) v - heisenbergTime R (heisenbergTime R D t) v‖ ≤
        (b*Real.exp (κ*|t|))*Real.exp (κ*|v|) := by
      rw [scOrbitAdd hQ,scOrbitAdd hR]
      apply (ht (v+t)).trans
      rw [mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb
      simpa [mul_add,add_comm] using mul_le_mul_of_nonneg_left (abs_add_le v t) hk0
    exact (screenOnce hQ hR _ _ hs hk0 hk (mul_nonneg hb (Real.exp_pos _).le) ht2).trans_eq (by ring)
  exact (screenOnce hQ hR _ _ hs hk0 hk (by positivity) bound).trans_eq (by ring)

theorem modularDoubleSech_continuous {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A : Matrix n n ℂ) :
    Continuous (fun s : ℝ => modularSechScreen Q (modularSechScreen Q A s) s) := by
  simp_rw [modularSechScreen_eq_bohr hQ, bohrMultiplier_comp,bohrMultiplier_eq_sum]
  apply continuous_finsetSum; intro i _
  apply continuous_finsetSum; intro j _
  have hc : Continuous (fun s : ℝ => (Real.cosh (s*(hQ.eigenvalues i-hQ.eigenvalues j)/4):ℂ)⁻¹) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (by fun_prop))).inv₀
      fun u => by change ((Real.cosh (u*(hQ.eigenvalues i-hQ.eigenvalues j)/4):ℝ):ℂ) ≠ 0; exact_mod_cast (Real.cosh_pos _).ne'
  exact (hc.mul hc).smul continuous_const

/-- If the two *undressed commutator* real-time histories have an exponential
Lieb--Robinson cut bound, the corresponding entire tanh transforms inherit
exponential locality, in physical norm with a volume-independent constant.
No singular-time or imaginary-time estimate occurs. -/
theorem modularTanh_cut_of_commutator_history {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hR : R.IsHermitian) (O V : Matrix n n ℂ) {x D ν θ : ℝ}
    (hD : 0≤D) (hν : 0≤ν) (hθ0 : 0≤θ) (hθ1 : θ≤1) (hκ : θ*ν<2*Real.pi)
    (ht : ∀ u, ‖heisenbergTime Q (Q*O-O*Q) u - heisenbergTime R (R*V-V*R) u‖ ≤
      D*min 1 (Real.exp (-x+ν*|u|))) :
    ‖bohrMultiplier hQ (fun ω => (Real.tanh (ω/4):ℂ)) O -
      bohrMultiplier hR (fun ω => (Real.tanh (ω/4):ℂ)) V‖ ≤
      (sechExpMoment (θ*ν))^2*D*Real.exp (-θ*x) := by
  let A := Q*O-O*Q
  let B := R*V-V*R
  have ht' u : ‖heisenbergTime Q A u - heisenbergTime R B u‖ ≤
      (D*Real.exp (-θ*x))*Real.exp ((θ*ν)*|u|) := by
    let w := -x+ν*|u|
    have hm : min 1 (Real.exp w) ≤ Real.exp (θ*w) := by
      by_cases h : 0 ≤ w
      · exact (min_le_left _ _).trans (Real.one_le_exp_iff.mpr (mul_nonneg hθ0 h))
      · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) (neg_nonneg.mpr (le_of_not_ge h))]))
    apply (ht u).trans
    rw [mul_assoc,← Real.exp_add]
    apply (mul_le_mul_of_nonneg_left hm hD).trans_eq
    dsimp only [w]; congr 2; ring
  have hbd (s : ℝ) (hs : s ∈ Ι (0:ℝ) 1) :
      ‖modularSechScreen Q (modularSechScreen Q A s) s - modularSechScreen R (modularSechScreen R B s) s‖ ≤
        (2*sechExpMoment (θ*ν))^2*(D*Real.exp (-θ*x)) := by
    rw [uIoc_of_le (by norm_num)] at hs
    exact modularDoubleSech_of_history hQ hR A B (by rw [abs_of_nonneg hs.1.le]; exact hs.2)
      (mul_nonneg hθ0 hν) hκ (mul_nonneg hD (Real.exp_pos _).le) ht'
  rw [modularTanh_realTime_commutator hQ,modularTanh_realTime_commutator hR,← smul_sub,
    ← intervalIntegral.integral_sub ((modularDoubleSech_continuous hQ A).intervalIntegrable _ _) ((modularDoubleSech_continuous hR B).intervalIntegrable _ _),
    norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  norm_num at h
  calc
    _ ≤ (1/4:ℝ)*((2*sechExpMoment (θ*ν))^2*(D*Real.exp (-θ*x))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); simpa only [neg_mul] using h
    _ = _ := by ring

end TFIMCKG
