module
public import TFIMCKG.ExteriorTiltedRestorationCollar

/-! Physical (6.7) with both screened commutator suppliers removed.
Only the genuinely dynamical commutator of the transported defect and
transport generator is required; it is paid separately by locality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 800000 in
theorem exterior_tilted_actual_607_of_collar
    {L : ℕ} (b : Boundary) (K g : ℝ) (i : Site L) (r R : ℕ) (hr : r≤R)
    (O O₀ : SpinCutMatrix (Site L×Bool)) (hO : O.IsHermitian)
    (F E X : SpinCutMatrix (Site L)) (hF : F.IsHermitian) (hE : E.IsHermitian)
    (d : ℝ) (hd : ‖O-O₀‖≤d)
    (hOC : O₀∈spinCutAlgebra (excitationPairedSet (spinLightConeBall b i r):Set (Site L×Bool)))
    (hFS : F∈spinCutAlgebra ((spinLightConeBall b i R:Set (Site L))ᶜ))
    (hES : E∈spinCutAlgebra ((spinLightConeBall b i R:Set (Site L))ᶜ))
    (hXS : X∈spinCutAlgebra ((spinLightConeBall b i R:Set (Site L))ᶜ))
    (T : ExteriorLROp (Site L)) (ε δ η M : ℝ)
    (hε : 0≤ε) (hε₁ : ε≤1) (hδ : 0≤δ) (hη : 0≤η) (hM : 0≤M)
    (hX : ‖X‖≤1) (hm : ‖E‖≤1/2) (hu : exteriorTiltReinstatementCost*‖E‖≤1/2) :
    let C := spinLightConeBall b i r
    let θ := exteriorFarVelocityFraction K g
    let κ := θ*exteriorFarVelocity K g
    let e := (2+10*(C.card:ℝ)*max |K| |g|)*‖O₀‖*Real.exp (-θ*((R-1-r:ℕ):ℝ))
    let Δ := d+(2*sechExpMoment κ)^2*e
    let D := exteriorLRPairedMap (Site L) O
    let Q₀ := hamiltonian L b K g+F
    let hQ₀ := (hamiltonian_isHermitian L b K g).add hF
    let Ω₀ := gaussianVectorizeEquiv _ (gibbsSqrt Q₀ hQ₀)
    let Ω := gaussianVectorizeEquiv _ (gibbsSqrt (Q₀+E) (hQ₀.add hE))
    ‖exteriorTiltCLMComm D T‖≤η →
    ‖exteriorNormalizedGibbsSource hQ₀ X-T‖≤M →
    (‖(exteriorNormalizedGibbsSource hQ₀ X-T) (D Ω₀)‖≤ε*‖D Ω₀‖+δ) →
    ‖D ((exteriorNormalizedGibbsSource (hQ₀.add hE) X-T) Ω)‖≤
      (2*ε+(2*M+1)*(exteriorTiltReinstatementCost*‖E‖))*‖D Ω‖+(2+M)*δ+(3+M)*Δ+η := by
  intro C θ κ e Δ D Q₀ hQ₀ Ω₀ Ω hT hBase h606
  have hΔ : 0≤Δ := by
    have hd₀ := (norm_nonneg _).trans hd
    unfold Δ e
    positivity
  have hSeg := exterior_tilt_restoration_collar b K g i r R hr O O₀ hO F E hF hE d hd hOC hFS hES
  let S := spinLightConeBall b i R
  let G := F+E
  have hG : G.IsHermitian := hF.add hE
  have hGS : G∈spinCutAlgebra ((S:Set (Site L))ᶜ) := (spinCutAlgebra _).add_mem hFS hES
  have hXX : X∈spinCutAlgebra ((↑(Finset.univ\S):Set (Site L))) := by
    simpa only [Finset.coe_sdiff,Finset.coe_univ,←Set.compl_eq_univ_sdiff] using hXS
  have hDisj : Disjoint S (Finset.univ\S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    exact (Finset.mem_sdiff.mp hs).2 hx
  have hs := (exterior_far_tfim_heat_and_source b K g i r R hr O O₀ hO G X hG
    ∅ (Finset.univ\S) d 0 hd le_rfl hOC hGS (Finset.disjoint_empty_right _) hXX hDisj).2
  have hb := exterior_tilt_normalized_source_comm_bound
    ((hamiltonian_isHermitian L b K g).add hG) X D (2*‖X‖*Δ) hs
  have hEq : hamiltonian L b K g+G=Q₀+E := by unfold Q₀ G; abel
  have hsrc {P P' : SpinCutMatrix (Site L)} (p : P.IsHermitian) (p' : P'.IsHermitian)
      (h : P=P') :
      exteriorNormalizedGibbsSource p X=exteriorNormalizedGibbsSource p' X := by
    subst P'
    rfl
  rw [hsrc ((hamiltonian_isHermitian L b K g).add hG) (hQ₀.add hE) hEq] at hb
  let A := exteriorNormalizedGibbsSource (hQ₀.add hE) X
  have hA : ‖exteriorTiltCLMComm D A‖≤Δ := by
    apply hb.trans
    calc
      _ = ‖X‖*Δ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hX hΔ).trans_eq (one_mul _)
  have hC : ‖exteriorTiltCLMComm D (A-T)‖≤Δ+η := by
    have heq : exteriorTiltCLMComm D (A-T)=
        exteriorTiltCLMComm D A-exteriorTiltCLMComm D T := by unfold exteriorTiltCLMComm; simp only [mul_sub,sub_mul]; abel
    rw [heq]
    exact (norm_sub_le ..).trans (add_le_add hA hT)
  have h7 := exterior_tilted_actual_607 Q₀ E X hQ₀ hE D T ε (δ+Δ) (Δ+η) M
    hε hε₁ (add_nonneg hδ hΔ) hM hX hm hu
    (fun v _=>(hSeg v).trans (mul_le_mul_of_nonneg_left
      (by linarith only [hδ] : Δ≤δ+Δ) (norm_nonneg E))) hBase hC
    (h606.trans (by linarith only [hΔ]))
  exact h7.trans_eq (by ring)
end TFIMCKG
