module
public import TFIMCKG.TransportGibbsScreen
public import TFIMCKG.ModularTanhCut
import all TFIMCKG.ModularTanhCut
import all TFIMCKG.ModularTanhScreen
import all TFIMCKG.GaussianOperatorIdentity
import all TFIMCKG.GaussianLocalParent

/-! Scalar-test variant of the two-sech real-time history estimate.
It resums the exact Gibbs source multiplier, with no norm bound on
the Hamiltonian and no need to estimate a singular kernel. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator Interval
variable {n : Type*} [Fintype n] [DecidableEq n]

def exteriorScreenWeight (u : ℝ) : ℝ := 2*gaussianParentTimeWeight u

theorem exteriorScreenWeight_nonneg (x : ℝ) : 0≤exteriorScreenWeight x :=
  mul_nonneg (by norm_num) (gaussianParentTimeWeight_pos x).le

theorem exteriorScreenWeight_integrable : Integrable exteriorScreenWeight :=
  integrable_gaussianParentTimeWeight.const_mul 2

theorem exteriorScreenWeight_mass : (∫ u : ℝ, exteriorScreenWeight u)=1 := by
  unfold exteriorScreenWeight
  rw [integral_const_mul,msWeightHalf]
  norm_num

private theorem exteriorScreenWeight_moment (κ : ℝ) :
    (∫ u : ℝ,exteriorScreenWeight u*Real.exp (κ*|u|))=2*sechExpMoment κ := by
  unfold exteriorScreenWeight sechExpMoment
  simp_rw [mul_assoc]
  rw [integral_const_mul]

/-- Exact averaging identity after any continuous real-linear test.
The shift gives the correct clock under the second sech averaging. -/
theorem exterior_test_screen_shift {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (T : Matrix n n ℂ →L[ℝ] ℝ) (A R : Matrix n n ℂ) (s t : ℝ) :
    T (heisenbergTime Q (modularSechScreen Q A s) t-R) =
      ∫ u : ℝ,exteriorScreenWeight u*T (heisenbergTime Q A (t+s*u)-R) := by
  let S := T.comp (heisenbergTimeCLM Q t)
  let f (u : ℝ) : Matrix n n ℂ := gaussianParentTimeWeight u • heisenbergTime Q A (s*u)
  have hf : Integrable f := weightOrbitInt hQ A s
  rw [map_sub]
  change S (2 • (∫ u,f u))-T R=_
  rw [map_nsmul,←S.integral_comp_comm hf,nsmul_eq_mul]
  let g (u : ℝ) := T (heisenbergTime Q A (t+s*u))
  have he (u : ℝ) : S (f u)=gaussianParentTimeWeight u*g u := by
    unfold S f g
    change (T.comp (heisenbergTimeCLM Q t)) (gaussianParentTimeWeight u • heisenbergTime Q A (s*u))=_
    rw [map_smul]
    change gaussianParentTimeWeight u*T (heisenbergTime Q (heisenbergTime Q A (s*u)) t)=_
    rw [scOrbitAdd hQ]
  simp_rw [he]
  rw [←integral_const_mul]
  have hI : Integrable (fun u=>exteriorScreenWeight u*g u) := by
    have hh := S.integrable_comp hf
    simp_rw [he] at hh
    exact hh.const_mul 2 |>.congr (ae_of_all _ fun u=>by unfold exteriorScreenWeight;ring)
  have hc : Integrable (fun u=>exteriorScreenWeight u*T R) := exteriorScreenWeight_integrable.mul_const _
  have hh : (∫ u : ℝ,exteriorScreenWeight u*T R)=T R := by
    rw [integral_mul_const,exteriorScreenWeight_mass,one_mul]
  have hE (u : ℝ) : exteriorScreenWeight u*T (heisenbergTime Q A (t+s*u)-R)=
      exteriorScreenWeight u*g u-exteriorScreenWeight u*T R := by
    rw [map_sub,mul_sub]
  simp_rw [hE]
  rw [integral_sub hI hc,hh]
  have hh' (u : ℝ) : 2*(gaussianParentTimeWeight u*g u)=exteriorScreenWeight u*g u := by
    unfold exteriorScreenWeight
    ring
  change (∫ u : ℝ,2*(gaussianParentTimeWeight u*g u))-T R =
    (∫ u : ℝ,exteriorScreenWeight u*g u)-T R
  simp_rw [hh']

theorem exterior_test_screen_bound {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (T : Matrix n n ℂ→L[ℝ]ℝ) (A R : Matrix n n ℂ) (s t z b κ : ℝ)
    (hs : |s|≤1) (hz : 0≤z) (hb : 0≤b) (hκ : 0≤κ) (hκ' : κ<2*Real.pi)
    (h : ∀ u : ℝ, |T (heisenbergTime Q A u-R)|≤z+b*Real.exp (κ*|u|)) :
    |T (heisenbergTime Q (modularSechScreen Q A s) t-R)|≤
      z+(2*sechExpMoment κ)*b*Real.exp (κ*|t|) := by
  rw [exterior_test_screen_shift hQ T A R]
  let v (u : ℝ) := exteriorScreenWeight u*T (heisenbergTime Q A (t+s*u)-R)
  let m (u : ℝ) := exteriorScreenWeight u*Real.exp (κ*|u|)
  let c := b*Real.exp (κ*|t|)
  have hm : Integrable m := by
    have hh := (moment_integrable hκ').const_mul 2
    exact hh.congr (ae_of_all _ fun u=>by unfold m exteriorScreenWeight;ring)
  have hcv (u : ℝ) : |v u|≤z*exteriorScreenWeight u+c*m u := by
    unfold v m
    rw [abs_mul,abs_of_nonneg (exteriorScreenWeight_nonneg _)]
    have hsu : |s*u|≤|u| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs
    have ht := (abs_add_le t (s*u)).trans (add_le_add le_rfl hsu)
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hκ)
    rw [mul_add,Real.exp_add] at hExp
    apply (mul_le_mul_of_nonneg_left (h (t+s*u)) (exteriorScreenWeight_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (le_refl z) (mul_le_mul_of_nonneg_left hExp hb))
      (exteriorScreenWeight_nonneg _)).trans_eq
    unfold c
    ring
  have hi : Integrable v := by
    have hc : Continuous (fun u : ℝ=>T (heisenbergTime Q A (t+s*u)-R)) :=
      T.continuous.comp (((continuous_iff_continuousAt.mpr
        (fun q=> (hasDerivAt_heisenbergTime_cut Q A q).continuousAt)).comp (by fun_prop)).sub continuous_const)
    have hW : Continuous exteriorScreenWeight := by
      unfold exteriorScreenWeight
      exact continuous_const.mul continuous_gaussianParentTimeWeight
    apply ((exteriorScreenWeight_integrable.const_mul z).add (hm.const_mul c)).mono'
      (hW.mul hc).aestronglyMeasurable
    apply ae_of_all
    intro u
    exact hcv u
  change |(∫ u : ℝ,v u)|≤_
  apply (norm_integral_le_integral_norm v).trans
  have hh := integral_mono hi.norm ((exteriorScreenWeight_integrable.const_mul z).add (hm.const_mul c)) hcv
  apply hh.trans_eq
  have hI :
      (∫ u : ℝ,z*exteriorScreenWeight u+c*m u) =
        (∫ u : ℝ,z*exteriorScreenWeight u)+(∫ u : ℝ,c*m u) :=
    integral_add (exteriorScreenWeight_integrable.const_mul z) (hm.const_mul c)
  change (∫ u : ℝ,z*exteriorScreenWeight u+c*m u)=_
  rw [hI,
    integral_const_mul,exteriorScreenWeight_mass,integral_const_mul,show (∫ u,m u)=2*sechExpMoment κ from
      exteriorScreenWeight_moment κ]
  unfold c
  ring

theorem exterior_test_gibbs_source_of_history {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (T : Matrix n n ℂ→L[ℝ]ℝ) (A : Matrix n n ℂ) (z b κ : ℝ)
    (hz : 0≤z) (hb : 0≤b) (hκ : 0≤κ) (hκ' : κ<2*Real.pi)
    (h : ∀ u : ℝ, |T (heisenbergTime Q A u-A)|≤z+b*Real.exp (κ*|u|)) :
    |T (gibbsSourceScreen Q A-A)|≤z+(2*sechExpMoment κ)^2*b := by
  have hm : 0≤sechExpMoment κ := integral_nonneg fun _=>mul_nonneg
    (gaussianParentTimeWeight_pos _).le (Real.exp_pos _).le
  let M := 2*sechExpMoment κ
  let f (s : ℝ) := modularSechScreen Q (modularSechScreen Q A s) s
  have hf : Continuous f := modularDoubleSech_continuous hQ A
  have hh (s : ℝ) (hs : s∈Ι (0:ℝ) 1) :
      |T (f s-A)|≤z+M^2*b := by
    have hs' : |s|≤1 := by
      rw [uIoc_of_le (by norm_num)] at hs
      rw [abs_of_nonneg hs.1.le]
      exact hs.2
    let B := modularSechScreen Q A s
    have h1 (t : ℝ) : |T (heisenbergTime Q B t-A)|≤z+(M*b)*Real.exp (κ*|t|) :=
      exterior_test_screen_bound hQ T A A s t z b κ hs' hz hb hκ hκ' h
    have hh := exterior_test_screen_bound hQ T B A s 0 z (M*b) κ hs' hz
      (mul_nonneg (by unfold M; positivity) hb) hκ hκ' h1
    rw [heisenbergTime_zero,abs_zero,mul_zero,Real.exp_zero,mul_one] at hh
    exact hh.trans_eq (by unfold M;ring)
  change |T ((∫ s in (0:ℝ)..1,f s)-A)|≤_
  have hc : Continuous (fun s=>f s-A) := hf.sub continuous_const
  have hI := hc.intervalIntegrable (μ:=volume) (0:ℝ) 1
  have he : (∫ s in (0:ℝ)..1,f s)-A=(∫ s in (0:ℝ)..1,f s-A) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable ..) (intervalIntegrable_const),
      intervalIntegral.integral_const]
    simp
  rw [he,←T.intervalIntegral_comp_comm hI]
  have hb' (u : ℝ) (hu : u ∈ Ι (0:ℝ) 1) :
      ‖T (f u-A)‖≤z+M^2*b := by simpa only [Real.norm_eq_abs] using hh u hu
  simpa only [sub_zero,abs_one,mul_one,Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb'

end TFIMCKG
