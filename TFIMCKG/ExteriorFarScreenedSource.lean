module
public import TFIMCKG.ExteriorFarGramHeat
public import TFIMCKG.TransportGibbsScreenCut
public import TFIMCKG.ExteriorFarTFIMHistoryComm
import all TFIMCKG.ModularTanhCut
import all TFIMCKG.ModularTanhScreen
import all TFIMCKG.GaussianCutFilter

/-! Far commutator for the exact normalized Gibbs-amplitude source
`tanh(ad Q/4)/(ad Q/4)`. Two normalized sech clocks suffice; no
partial-fraction expansion, additional assumption, or cutoff in Q. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator Interval BigOperators
variable {n V : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

private theorem exterior_far_heisenberg_screen_shift {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (s u : ℝ) :
    heisenbergTime Q (modularSechScreen Q A s) u =
      2 • (∫ v : ℝ,gaussianParentTimeWeight v • heisenbergTime Q A (u+s*v)) := by
  let E : Matrix n n ℂ→L[ℂ]Matrix n n ℂ :=
    (LinearMap.mulLeftRight ℂ (NormedSpace.exp ((Complex.I*(u:ℂ)) • Q),
      NormedSpace.exp ((-Complex.I*(u:ℂ)) • Q))).toContinuousLinearMap
  let f (v : ℝ) := gaussianParentTimeWeight v • heisenbergTime Q A (s*v)
  have hf : Integrable f := weightOrbitInt hQ A s
  change E (2 • (∫ v : ℝ,f v))=_
  have hlin : (∫ v : ℝ,E (f v))=E (∫ v : ℝ,f v) :=
    (E.restrictScalars ℝ).integral_comp_comm hf
  rw [map_nsmul,←hlin]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro v
  change (E.restrictScalars ℝ) (gaussianParentTimeWeight v • heisenbergTime Q A (s*v))=_
  rw [map_smul]
  congr 1
  exact heisenbergTime_add_cut hQ A u (s*v)

/-- A single normalized sech average preserves the exact constant part of
the bound and charges the true exponential moment on its dynamical part. -/
theorem exterior_far_sech_screen_history {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (D : Matrix n n ℂ→L[ℂ]V)
    (s u κ d e : ℝ) (hs : |s|≤1) (hκ : 0≤κ) (hk : κ<2*Real.pi)
    (he : 0≤e)
    (h : ∀ v,‖D (heisenbergTime Q A v)‖≤d+e*Real.exp (κ*|v|)) :
    ‖D (heisenbergTime Q (modularSechScreen Q A s) u)‖ ≤
      d+(2*sechExpMoment κ)*e*Real.exp (κ*|u|) := by
  let f (v : ℝ) := gaussianParentTimeWeight v • heisenbergTime Q A (u+s*v)
  let g (v : ℝ) := d*gaussianParentTimeWeight v+
    (e*Real.exp (κ*|u|))*(gaussianParentTimeWeight v*Real.exp (κ*|v|))
  let A' := heisenbergTime Q A u
  have hf : Integrable f := by
    have hi : Integrable (fun v : ℝ=>gaussianParentTimeWeight v • heisenbergTime Q A' (s*v)) :=
      weightOrbitInt hQ A' s
    apply hi.congr (ae_of_all _ ?_)
    intro v
    change gaussianParentTimeWeight v • heisenbergTime Q (heisenbergTime Q A u) (s*v)=f v
    rw [heisenbergTime_add_cut hQ A,add_comm (s*v) u] <;> rfl
  have hg₁ := integrable_gaussianParentTimeWeight.const_mul d
  have hg₂ := (moment_integrable hk).const_mul (e*Real.exp (κ*|u|))
  have hg : Integrable g := hg₁.add hg₂
  have hlin : (∫ v : ℝ,D (f v))=D (∫ v : ℝ,f v) :=
    (D.restrictScalars ℝ).integral_comp_comm hf
  rw [exterior_far_heisenberg_screen_shift hQ, map_nsmul]
  change ‖(2:ℕ) • D (∫ v : ℝ,f v)‖≤_
  rw [←hlin]
  rw [←Nat.cast_smul_eq_nsmul ℝ]
  change ‖(2:ℝ) • (∫ v : ℝ,D (f v))‖≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hmain : ‖∫ v : ℝ,D (f v)‖≤∫ v : ℝ,g v := by
    apply norm_integral_le_of_norm_le hg
    apply ae_of_all
    intro v
    have hv : |s*v|≤|v| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg v) hs
    have hp : Real.exp (κ*|u+s*v|)≤Real.exp (κ*|u|)*Real.exp (κ*|v|) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left ((abs_add_le u (s*v)).trans (add_le_add_right hv _)) hκ
    change ‖(D.restrictScalars ℝ) (gaussianParentTimeWeight v • heisenbergTime Q A (u+s*v))‖≤_
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (gaussianParentTimeWeight_pos v).le]
    have hx := (h (u+s*v)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp he))
    apply (mul_le_mul_of_nonneg_left hx (gaussianParentTimeWeight_pos v).le).trans_eq
    unfold g
    ring
  apply (mul_le_mul_of_nonneg_left hmain (by norm_num)).trans_eq
  unfold g
  rw [integral_add hg₁ hg₂,integral_const_mul,integral_const_mul,msWeightHalf,sechExpMoment]
  ring

theorem exterior_far_gibbs_screen_of_history {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (D : Matrix n n ℂ→L[ℂ]V)
    (κ d e : ℝ) (hκ : 0≤κ) (hk : κ<2*Real.pi) (he : 0≤e)
    (h : ∀ v,‖D (heisenbergTime Q A v)‖≤d+e*Real.exp (κ*|v|)) :
    ‖D (gibbsSourceScreen Q A)‖≤d+(2*sechExpMoment κ)^2*e := by
  unfold gibbsSourceScreen
  let f (s : ℝ) := modularSechScreen Q (modularSechScreen Q A s) s
  have hi : IntervalIntegrable f volume (0:ℝ) 1 :=
    (modularDoubleSech_continuous hQ A).intervalIntegrable 0 1
  have hlin : (∫ s : ℝ in (0:ℝ)..1,D (f s))=D (∫ s : ℝ in (0:ℝ)..1,f s) :=
    (D.restrictScalars ℝ).intervalIntegral_comp_comm hi
  change ‖D (∫ s : ℝ in (0:ℝ)..1,f s)‖≤_
  rw [←hlin]
  suffices hbound : ∀ s ∈ Ι (0:ℝ) 1, ‖D (f s)‖ ≤ d+(2*sechExpMoment κ)^2*e by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  intro s hs
  rw [uIoc_of_le (by norm_num)] at hs
  have hss : |s|≤1 := by rw [abs_of_nonneg hs.1.le]; exact hs.2
  have hp : 0≤sechExpMoment κ := integral_nonneg fun v =>
    mul_nonneg (gaussianParentTimeWeight_pos v).le (Real.exp_pos _).le
  have h₁ u := exterior_far_sech_screen_history hQ A D s u κ d e hss hκ hk he h
  have h₂ := exterior_far_sech_screen_history hQ (modularSechScreen Q A s) D s 0 κ d
    ((2*sechExpMoment κ)*e) hss hκ hk (by positivity) h₁
  rw [heisenbergTime_zero,abs_zero,mul_zero,Real.exp_zero,mul_one] at h₂
  convert h₂ using 1 <;> ring

variable [Nonempty n]

/-- In the two physical regular representations, the commutator has the
same bound; the centered scalar in the Gibbs derivative commutes exactly. -/
theorem exterior_far_screened_multiplier_of_history {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ)
    (O : EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n))
    (left : Bool) (κ d e : ℝ) (hκ : 0≤κ) (hk : κ<2*Real.pi) (he : 0≤e)
    (h : ∀ v,‖O*exteriorMultiplier left (heisenbergTime Q A v)-
      exteriorMultiplier left (heisenbergTime Q A v)*O‖≤d+e*Real.exp (κ*|v|)) :
    ‖O*exteriorMultiplier left (gibbsSourceScreen Q A)-
      exteriorMultiplier left (gibbsSourceScreen Q A)*O‖≤d+(2*sechExpMoment κ)^2*e :=
  exterior_far_gibbs_screen_of_history hQ A (exteriorFarCLMComm O left) κ d e hκ hk he h

end TFIMCKG
