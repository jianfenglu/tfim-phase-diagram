module
public import TFIMCKG.ExteriorTiltedPhysical607
public import TFIMCKG.ExteriorFarTFIMHeatAndSource

/-! The restoration segment satisfies the far source bound uniformly
over the exterior tilt, with no support restriction beyond the central
collar. In particular the paid size of the segment direction is its
operator norm, not its number of terms. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 800000 in
theorem exterior_tilt_restoration_collar
    {L : ℕ} (b : Boundary) (K g : ℝ) (i : Site L) (r R : ℕ) (hr : r≤R)
    (O O₀ : SpinCutMatrix (Site L×Bool)) (hO : O.IsHermitian)
    (F E : SpinCutMatrix (Site L)) (hF : F.IsHermitian) (hE : E.IsHermitian)
    (d : ℝ) (hd : ‖O-O₀‖≤d)
    (hOC : O₀∈spinCutAlgebra (excitationPairedSet (spinLightConeBall b i r):Set (Site L×Bool)))
    (hFS : F∈spinCutAlgebra ((spinLightConeBall b i R:Set (Site L))ᶜ))
    (hES : E∈spinCutAlgebra ((spinLightConeBall b i R:Set (Site L))ᶜ)) :
    let C := spinLightConeBall b i r
    let θ := exteriorFarVelocityFraction K g
    let κ := θ*exteriorFarVelocity K g
    let e := (2+10*(C.card:ℝ)*max |K| |g|)*‖O₀‖*Real.exp (-θ*((R-1-r:ℕ):ℝ))
    let A := exteriorLRPairedMap (Site L) O
    let hQ₀ := (hamiltonian_isHermitian L b K g).add hF
    ∀v : ℝ,
      let hQv := hQ₀.add (hE.smul (show IsSelfAdjoint (v:ℂ) from Complex.conj_ofReal v))
      ‖exteriorTiltCLMComm A (exteriorNormalizedGibbsSource hQv E)‖≤
        ‖E‖*(d+(2*sechExpMoment κ)^2*e) := by
  intro C θ κ e A hQ₀ v hQv
  let S := spinLightConeBall b i R
  let G := F+(v:ℂ) • E
  have hG : G.IsHermitian := hF.add (hE.smul (show IsSelfAdjoint (v:ℂ) from Complex.conj_ofReal v))
  have hGS : G∈spinCutAlgebra ((S:Set (Site L))ᶜ) :=
    (spinCutAlgebra _).add_mem hFS ((spinCutAlgebra _).smul_mem hES (v:ℂ))
  have hYY : E∈spinCutAlgebra ((↑(Finset.univ\S):Set (Site L))) := by
    simpa only [Finset.coe_sdiff,Finset.coe_univ,←Set.compl_eq_univ_sdiff] using hES
  have hDisj : Disjoint S (Finset.univ\S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    exact (Finset.mem_sdiff.mp hs).2 hx
  have hs := (exterior_far_tfim_heat_and_source b K g i r R hr O O₀ hO G E hG
    ∅ (Finset.univ\S) d 0 hd le_rfl hOC hGS (Finset.disjoint_empty_right _) hYY hDisj).2
  have hb := exterior_tilt_normalized_source_comm_bound
    ((hamiltonian_isHermitian L b K g).add hG) E A
    (2*‖E‖*(d+(2*sechExpMoment κ)^2*e)) hs
  have hEq : hamiltonian L b K g+G=(hamiltonian L b K g+F)+(v:ℂ) • E := by
    unfold G
    abel
  have hsrc {P P' : SpinCutMatrix (Site L)} (p : P.IsHermitian) (p' : P'.IsHermitian)
      (h : P=P') :
      exteriorNormalizedGibbsSource p E=exteriorNormalizedGibbsSource p' E := by
    subst P'
    rfl
  rw [hsrc ((hamiltonian_isHermitian L b K g).add hG) hQv hEq] at hb
  unfold exteriorTiltCLMComm
  exact hb.trans_eq (by ring)

end TFIMCKG
