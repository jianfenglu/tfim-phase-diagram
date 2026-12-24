module
public import TFIMCKG.TransportGibbsScreen
public import TFIMCKG.ModularTanhCut
public import TFIMCKG.TFIMPartnerSourceCut

/-! Spatial cut stability for the regular Gibbs-amplitude source. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator Interval
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Any real-time Lieb--Robinson cut bound for the undressed sources
gives exponential cut stability of the actual Gibbs source filter. -/
theorem gibbsSourceScreen_cut_of_history {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hR : R.IsHermitian) (A B : Matrix n n ℂ) {x D ν θ : ℝ}
    (hD : 0≤D) (hν : 0≤ν) (hθ0 : 0≤θ) (hθ1 : θ≤1) (hκ : θ*ν<2*Real.pi)
    (ht : ∀ u, ‖heisenbergTime Q A u - heisenbergTime R B u‖ ≤
      D*min 1 (Real.exp (-x+ν*|u|))) :
    ‖gibbsSourceScreen Q A - gibbsSourceScreen R B‖ ≤
      (2*sechExpMoment (θ*ν))^2*(D*Real.exp (-θ*x)) := by
  have ht' u : ‖heisenbergTime Q A u - heisenbergTime R B u‖ ≤
      (D*Real.exp (-θ*x))*Real.exp ((θ*ν)*|u|) := by
    let w := -x+ν*|u|
    have hm : min 1 (Real.exp w) ≤ Real.exp (θ*w) := by
      by_cases h : 0 ≤ w
      · exact (min_le_left _ _).trans (Real.one_le_exp_iff.mpr (mul_nonneg hθ0 h))
      · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr
          (by nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) (neg_nonneg.mpr (le_of_not_ge h))]))
    apply (ht u).trans
    rw [mul_assoc,← Real.exp_add]
    apply (mul_le_mul_of_nonneg_left hm hD).trans_eq
    dsimp only [w]; congr 2; ring
  have hbd (s : ℝ) (hs : s ∈ Ι (0:ℝ) 1) :
      ‖modularSechScreen Q (modularSechScreen Q A s) s -
        modularSechScreen R (modularSechScreen R B s) s‖ ≤
        (2*sechExpMoment (θ*ν))^2*(D*Real.exp (-θ*x)) := by
    rw [uIoc_of_le (by norm_num)] at hs
    exact modularDoubleSech_of_history hQ hR A B (by rw [abs_of_nonneg hs.1.le]; exact hs.2)
      (mul_nonneg hθ0 hν) hκ (mul_nonneg hD (Real.exp_pos _).le) ht'
  unfold gibbsSourceScreen
  rw [← intervalIntegral.integral_sub ((modularDoubleSech_continuous hQ A).intervalIntegrable _ _)
    ((modularDoubleSech_continuous hR B).intervalIntegrable _ _)]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

theorem gibbsSourceScreen_mem_spinAlg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set ι) (Q A : SpinCutMatrix ι)
    (hQ : Q ∈ spinCutAlgebra S) (hA : A ∈ spinCutAlgebra S) :
    gibbsSourceScreen Q A ∈ spinCutAlgebra S := by
  let M := (spinCutAlgebra S).toSubmodule.restrictScalars ℝ
  let f (s : ℝ) : M := ⟨modularSechScreen Q (modularSechScreen Q A s) s,
    modularSechScreen_mem_spinAlg S Q _ hQ (modularSechScreen_mem_spinAlg S Q A hQ hA s) s⟩
  unfold gibbsSourceScreen
  have he : (∫ s : ℝ in (0:ℝ)..1, modularSechScreen Q (modularSechScreen Q A s) s) =
      M.subtypeₗᵢ (∫ s : ℝ in (0:ℝ)..1, f s) := M.subtypeₗᵢ.intervalIntegral_comp_comm f
  rw [he]
  exact (∫ s : ℝ in (0:ℝ)..1, f s).property

/-- True finite TFIM, including periodic wraparound: replacing the physical
Hamiltonian by its ball restriction gives an exponentially accurate approximation
to the source filter, with only the size of the original source region in the
prefactor. -/
theorem tfim_gibbsSourceScreen_cut_exp (L : ℕ) (b : Boundary) (K g : ℝ) (x : Site L)
    (ℓ r : ℕ) (hℓr : ℓ≤r) (W : Finset (Site L)) (hW : W ⊆ spinLightConeBall b x ℓ)
    (O : SpinCutMatrix (Site L)) (hO : O ∈ spinCutAlgebra (W : Set _)) :
    let M := max |K| |g|
    let ν := 1+20*M*Real.exp 1
    let θ := Real.pi/(Real.pi+ν)
    let Q := hamiltonian L b K g
    let R := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
    ‖gibbsSourceScreen Q O - gibbsSourceScreen R O‖ ≤
      (2*sechExpMoment (θ*ν))^2*((2+10*(W.card:ℝ)*M)*‖O‖*
        Real.exp (-θ*((r:ℝ)-1-(ℓ:ℝ)))) := by
  intro M ν θ Q R
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  have hν : 0≤ν := by dsimp [ν]; positivity
  have hden := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hθ : 0≤θ := (div_pos Real.pi_pos hden).le
  have hle : θ≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hv : θ*ν<2*Real.pi := by
    change Real.pi/(Real.pi+ν)*ν<_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
    nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le hν]
  exact gibbsSourceScreen_cut_of_history (hamiltonian_isHermitian L b K g)
    (isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g)
    O O (by positivity) hν hθ hle hv
    (tfim_region_realTimeCut_ball L b K g x ℓ r hℓr W hW O hO)


end TFIMCKG
