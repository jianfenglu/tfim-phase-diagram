module
public import TFIMCKG.ExteriorThermalCutFactors

/-! The estimates for a common collar can be chosen simultaneously for
every pair of couplings in a bounded box. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem exterior_increase_history_bound {v w D E x t : ℝ}
    (hD : 0≤D) (hDE : D≤E) (hvw : v≤w) :
    D*min 1 (Real.exp (-x+v*|t|))≤E*min 1 (Real.exp (-x+w*|t|)) := by
  apply mul_le_mul hDE _ (le_min zero_le_one (Real.exp_pos _).le) (hD.trans hDE)
  apply min_le_min le_rfl
  apply Real.exp_le_exp.mpr
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hvw (abs_nonneg t))

set_option maxHeartbeats 900000 in
theorem exterior_tfim_uniform_ball_heat_cut_error (M : ℝ) (hM : 0≤M) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧ ∀ (K g : ℝ), max |K| |g|≤M →
      ∀ (L : ℕ) (b : Boundary) (i : Site L) (r ℓ : ℕ),r+1<ℓ → ∀ (t : ℝ),0≤t →
      let B := spinLightConeBall b i r
      let S := spinLightConeBall b i ℓ
      let hQ := hamiltonian_isHermitian L b K g
      let hR := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
      let p := exteriorTFIMRegionalProposal L B
      ‖exteriorDoubledHeatEuclidean hQ p t-exteriorDoubledHeatEuclidean hR p t‖≤
        t*(B.card:ℝ)*C*Real.exp (-c*((ℓ:ℝ)-(r:ℝ)-1)) := by
  let D := 2*(2+10*M)
  let ν := 1+20*M*Real.exp 1
  obtain ⟨C,c,hC,hc,hh⟩ := exterior_doubled_cut_from_real_time.{0,0}
    (D:=D) (ν:=ν) (by unfold D; positivity) (by unfold ν; positivity)
  refine ⟨3*C,c,by positivity,hc,?_⟩
  intro K g hKg L b i r ℓ hℓ t ht B S hQ hR p
  let E := StarAlgHom.id ℂ (SpinCutMatrix (Site L))
  have hE : Function.Injective E := fun _ _ h=>h
  let w := ℓ-r-1
  have hw : 0<w := by unfold w; omega
  have hcast : (w:ℝ)=(ℓ:ℝ)-(r:ℝ)-1 := by
    unfold w
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  have hs (x : B) : spinLightConeBall b x (w+1)⊆S :=
    exterior_tfim_ball_contained_collar b i x r ℓ hℓ.le x.property
  have hp (a : B×Fin 3) : (p a).IsHermitian := pauliProposals_isHermitian L _
  have hn (a : B×Fin 3) : ‖p a‖≤1 := norm_pauliProposals_spectral_le ..
  have hrt (a : B×Fin 3) (u : ℝ) :
      ‖heisenbergTime (hamiltonian L b K g) (p a) u-
      heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) (p a) u‖ ≤
      D*min 1 (Real.exp (-((w:ℝ)-1)+ν*|u|)) := by
    have he := exterior_common_collar_pauli_clock b K g S a.1 w hw (hs a.1) E hE 0
      Matrix.isHermitian_zero (fun _ _=>Commute.zero_left _) a.2 u
    change ‖heisenbergTime (hamiltonian L b K g+0) (p a) u-
      heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) (p a) u‖ ≤ _ at he
    rw [add_zero] at he
    apply he.trans
    have hKabs : (0:ℝ)≤max |K| |g| := (abs_nonneg K).trans (le_max_left ..)
    apply exterior_increase_history_bound (D:=2*(2+10*max |K| |g|))
      (v:=1+20*(max |K| |g|)*Real.exp 1) (by positivity)
    · unfold D
      linarith only [hKg]
    · unfold ν
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hKg (by norm_num)) (Real.exp_pos 1).le)
  have h := (hh hQ hR p hp hn w hrt).2 t ht
  rw [hcast] at h
  apply h.trans_eq
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem exterior_tfim_uniform_screen_cut_error (M : ℝ) (hM : 0≤M)
    (K g : ℝ) (hKg : max |K| |g|≤M)
    (L : ℕ) (b : Boundary) (x : Site L) (r ℓ : ℕ) (hrℓ : r≤ℓ)
    (X : SpinCutMatrix (Site L)) (hX : X∈spinCutAlgebra (spinLightConeBall b x r:Set _)) :
    let ν := 1+20*M*Real.exp 1
    let θ := Real.pi/(Real.pi+ν)
    let Q := hamiltonian L b K g
    let Rc := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x ℓ) K g
    ‖gibbsSourceScreen Q X - gibbsSourceScreen Rc X‖ ≤
      (2*sechExpMoment (θ*ν))^2*((2+10*((spinLightConeBall b x r).card:ℝ)*M)*‖X‖*
        Real.exp (-θ*((ℓ:ℝ)-1-(r:ℝ)))) := by
  intro ν θ Q Rc
  have hν : 0≤ν := by unfold ν;positivity
  have hden := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hθ : 0≤θ := (div_pos Real.pi_pos hden).le
  have hle : θ≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hv : θ*ν<2*Real.pi := by
    change Real.pi/(Real.pi+ν)*ν<_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
    nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le hν]
  let W := spinLightConeBall b x r
  have hi := gibbsSourceScreen_cut_of_history (hamiltonian_isHermitian L b K g)
    (isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x ℓ) K g)
    X X (x:=(ℓ:ℝ)-1-(r:ℝ)) (D:=(2+10*(W.card:ℝ)*M)*‖X‖)
    (by positivity) hν hθ hle hv
  apply hi
  intro u
  apply (tfim_region_realTimeCut_ball L b K g x r ℓ hrℓ W (by rfl) X hX u).trans
  apply exterior_increase_history_bound (by positivity)
  · gcongr
  · unfold ν
    gcongr

end TFIMCKG
