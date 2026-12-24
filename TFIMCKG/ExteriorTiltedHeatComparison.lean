module
public import TFIMCKG.ExteriorUniformCollarClock
public import TFIMCKG.ExteriorHeatVectorCoords

/-! Heat comparison for H+F regardless of the strength of Hermitian
strictly exterior F. This instantiates the low-frequency mismatch in
the tilted defect with the true Gaussian clocks. It is a dynamical
common-mesh lemma, not a claim of static LPPL. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 900000 in
theorem exterior_tilted_uniform_ball_heat_common_cut (M : ℝ) (hM : 0≤M) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧ ∀ (K g : ℝ), max |K| |g|≤M →
      ∀ (L : ℕ) (b : Boundary) (i : Site L) (r ℓ : ℕ),r+1<ℓ → ∀ (t : ℝ),0≤t →
      let B := spinLightConeBall b i r
      let S := spinLightConeBall b i ℓ
      ∀ (F : SpinCutMatrix (Site L)) (hF : F.IsHermitian),
      F∈spinCutAlgebra ((S:Set (Site L))ᶜ) →
      let hQ := (hamiltonian_isHermitian L b K g).add hF
      let hR := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
      let p := exteriorTFIMRegionalProposal L B
      ‖exteriorDoubledHeatEuclidean hQ p t-exteriorDoubledHeatEuclidean hR p t‖≤
        t*(B.card:ℝ)*C*Real.exp (-c*((ℓ:ℝ)-(r:ℝ)-1)) := by
  let D := 2*(2+10*M)
  let ν := 1+20*M*Real.exp 1
  obtain ⟨C,c,hC,hc,hh⟩ := exterior_doubled_cut_from_real_time.{0,0}
    (D:=D) (ν:=ν) (by unfold D; positivity) (by unfold ν; positivity)
  refine ⟨3*C,c,by positivity,hc,?_⟩
  intro K g hKg L b i r ℓ hℓ t ht B S F hF hFs hQ hR p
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
      ‖heisenbergTime (hamiltonian L b K g+F) (p a) u-
      heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) (p a) u‖ ≤
      D*min 1 (Real.exp (-((w:ℝ)-1)+ν*|u|)) := by
    have hsub : (spinLightConeBall b a.1.1 w:Set (Site L))⊆(S:Set (Site L)) := by
      intro y hy
      apply hs a.1
      exact (mem_spinLightConeBall_iff_dist b a.1.1 y (w+1)).mpr
        (((mem_spinLightConeBall_iff_dist b a.1.1 y w).mp hy).trans_le (Nat.le_succ _))
    have hadd : Disjoint ((S:Set (Site L))ᶜ) (spinLightConeBall b a.1.1 w:Set (Site L)) := by
      rw [Set.disjoint_left]
      intro y hy hY
      exact hy (hsub hY)
    have he := exterior_common_collar_pauli_clock b K g S a.1 w hw (hs a.1) E hE F
      hF (fun _ hX=>commute_of_spinCutAlgebra_disjoint hadd hFs hX) a.2 u
    change ‖heisenbergTime (hamiltonian L b K g+F) (p a) u-
      heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) (p a) u‖ ≤ _ at he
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
/-- Compare tilted and original regional filters through a shared physical cut. -/
theorem exterior_tilted_uniform_ball_heat_difference (M : ℝ) (hM : 0≤M) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧ ∀ (K g : ℝ),max |K| |g|≤M →
      ∀ (L : ℕ) (b : Boundary) (i : Site L) (r ℓ : ℕ),r+1<ℓ →
      ∀ (t : ℝ),0≤t →
      let B := spinLightConeBall b i r
      let S := spinLightConeBall b i ℓ
      ∀ (F : SpinCutMatrix (Site L)) (hF : F.IsHermitian),
      F∈spinCutAlgebra ((S:Set (Site L))ᶜ) →
      let hQ := (hamiltonian_isHermitian L b K g).add hF
      let hH := hamiltonian_isHermitian L b K g
      let p := exteriorTFIMRegionalProposal L B
      ‖exteriorDoubledHeatEuclidean hQ p t-exteriorDoubledHeatEuclidean hH p t‖≤
        t*(B.card:ℝ)*C*Real.exp (-c*((ℓ:ℝ)-(r:ℝ)-1)) := by
  obtain ⟨C,c,hC,hc,hcut⟩ := exterior_tilted_uniform_ball_heat_common_cut M hM
  refine ⟨2*C,c,by positivity,hc,?_⟩
  intro K g hKg L b i r ℓ hℓ t ht B S F hF hFs hQ hH p
  let hR := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
  let Cut := exteriorDoubledHeatEuclidean hR p t
  have h₁ := hcut K g hKg L b i r ℓ hℓ t ht F hF hFs
  have hzero : (0:SpinCutMatrix (Site L))∈spinCutAlgebra ((S:Set (Site L))ᶜ) :=
    (spinCutAlgebra ((S:Set (Site L))ᶜ)).zero_mem
  have h₂ := hcut K g hKg L b i r ℓ hℓ t ht 0 Matrix.isHermitian_zero hzero
  have hz : exteriorDoubledHeatEuclidean (hH.add Matrix.isHermitian_zero) p t=
      exteriorDoubledHeatEuclidean hH p t := exterior_heat_eq_of_hamiltonian (add_zero _) _ _ _ _
  change ‖exteriorDoubledHeatEuclidean (hH.add Matrix.isHermitian_zero) p t-Cut‖≤_ at h₂
  rw [hz] at h₂
  have hh := norm_sub_le_norm_sub_add_norm_sub
    (exteriorDoubledHeatEuclidean hQ p t) Cut (exteriorDoubledHeatEuclidean hH p t)
  rw [norm_sub_rev Cut] at hh
  exact (hh.trans (add_le_add h₁ h₂)).trans_eq (by ring)

variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

/-- Stationarity still holds for the actual arbitrary-tilted Gibbs vector;
no hard-coded TFIM Hamiltonian is required by the fixed-point identity. -/
theorem exterior_tilted_heat_fixes_gibbs {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀a,(p a).IsHermitian) (t : ℝ) :
    let Ω := gaussianVectorizeEquiv n (gibbsSqrt Q hQ)
    exteriorDoubledHeatEuclidean hQ p t Ω=Ω := by
  intro Ω
  let G := exteriorParentEuclideanMatrix hQ p
  have h : Matrix.toEuclideanCLM (𝕜:=ℂ) G Ω=0 := by
    change transportHeatAction (transportEuclideanMatrix (-gaussianVectorGenerator hQ p)) Ω=0
    rw [transportEuclideanMatrix_action]
    change -(gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n (gibbsSqrt Q hQ)))=0
    rw [gaussianVectorGenerator_vec,gaussianDoubledGenerator_gibbsSqrt hQ p hp,map_zero,neg_zero]
  have hG : G.mulVec (WithLp.ofLp Ω)=0 := by
    have hh := congrArg WithLp.ofLp h
    rw [Matrix.ofLp_toEuclideanCLM] at hh
    exact hh
  rw [exteriorDoubledHeatEuclidean_eq_matrix]
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM]
  exact purificationHeatP_fix_null t (WithLp.ofLp Ω) hG

end TFIMCKG
