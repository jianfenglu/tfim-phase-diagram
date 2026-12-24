module
public import TFIMCKG.TFIMFarFieldPropagation
public import TFIMCKG.GaussianGeneratorSensitivity
public import TFIMCKG.RegionalDuhamel

/-! Arbitrary exterior perturbations, idle references, the actual regional
Gaussian generator and its exact finite-time semigroup. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
universe uAnc

/-- The physical far-field comparison from the addendum to Lemma 5.8.
A joint exterior operator V (of any norm) may act in any amplified
physical register E, so the constants do not depend on the idle reference.
We prove both induced-Heisenberg generator and semigroup bounds in the
amplified physical model; no LPPL, dynamical mixing or small field premise. -/
theorem tfimRegional_far_field_comparison (K g : ℝ) :
    ∃ θ C : ℝ,0<θ ∧ θ≤1 ∧ 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (B : Finset (Site L)) (r : ℕ),0<r →
    ∀ {m : Type uAnc} [Fintype m] [DecidableEq m] [Nonempty m]
      (E : SpinCutMatrix (Site L) →⋆ₐ[ℂ] Matrix m m ℂ), Function.Injective E →
    ∀ (V : Matrix m m ℂ) (hV : V.IsHermitian),
    (∀x∈B,∀A∈spinCutAlgebra (spinLightConeBall b x r : Set (Site L)), Commute V (E A)) →
    let H := physicalEmbedding_hermitian E (hamiltonian_isHermitian L b K g)
    let p (a : B×Fin 3) := E (pauliProposals L (a.1.1,a.2))
    let P := (gaussianHeisenbergLinearMap (H.add hV) p).toContinuousLinearMap
    let R := (gaussianHeisenbergLinearMap H p).toContinuousLinearMap
    ‖P-R‖ ≤ (B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1)) ∧
    ∀t : ℝ,0≤t → ‖NormedSpace.exp (t•P)-NormedSpace.exp (t•R)‖≤t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1)) := by
  let M := max |K| |g|
  let D := 2+10*M
  let ν := 1+20*M*Real.exp 1
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left ..)
  have hD : 0≤D := by dsimp only [D];positivity
  have hν : 0≤ν := by dsimp only [ν];positivity
  obtain ⟨θ,C,hθ,hle,hC,hh⟩ := gaussian_generator_sensitivity.{uAnc,0} (2*D) ν (by positivity) hν
  refine ⟨θ,3*C,hθ,hle,by positivity,?_⟩
  intro L b B r hr m _ _ _ E he V hV hfar H p P R
  have hp (a : B×Fin 3) : (p a).IsHermitian := physicalEmbedding_hermitian E (pauliProposals_isHermitian L _)
  have hm (a : B×Fin 3) : ‖p a‖≤1 := by
    rw [show ‖p a‖=‖pauliProposals L (a.1.1,a.2)‖ from NonUnitalStarAlgHom.norm_map E he _]
    exact norm_pauliProposals_spectral_le .. 
  have ht (i : B×Fin 3) (t : ℝ) :
      ‖heisenbergTime (E (hamiltonian L b K g)+V) (p i) t -
        heisenbergTime (E (hamiltonian L b K g)) (p i) t‖ ≤
      2*D*min 1 (Real.exp (-((r:ℝ)-1)+ν*|t|)) := by
    let A := pauliProposals L (i.1.1,i.2)
    let G := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i.1.1 r) K g
    let T := E (heisenbergTime G A t)
    have ha := tfim_tilted_pauliTime_cut_ball b K g i.1.1 r hr E he V hV (hfar i.1.1 i.1.2) i.2 t
    have hb : ‖T-heisenbergTime (E (hamiltonian L b K g)) (p i) t‖≤D*min 1 (Real.exp (-((r:ℝ)-1)+ν*|t|)) := by
      change ‖E (heisenbergTime G A t)-heisenbergTime _ (E A) t‖≤_
      rw [←physicalEmbedding_heisenbergTime,←map_sub,NonUnitalStarAlgHom.norm_map E he,norm_sub_rev]
      exact tfim_pauli_realTimeCut_ball L b K g i.1.1 r hr i.2 t 
    exact (norm_sub_le_norm_sub_add_norm_sub _ T _).trans ((add_le_add ha hb).trans_eq (by ring))
  have h := hh (H.add hV) H p hp hm ((r:ℝ)-1) (sub_nonneg.mpr (by exact_mod_cast hr)) ht
  have hG : ‖P-R‖≤(B.card:ℝ)*(3*C)*Real.exp (-θ*((r:ℝ)-1)) := by
    apply h.trans_eq
    simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  exact ⟨hG,fun t ht=> (gaussianRegionalSemigroup_cut_error (H.add hV) H p p hp hp t ht).trans
    ((mul_le_mul_of_nonneg_left hG ht).trans_eq (by ring))⟩

end TFIMCKG
