module
public import TFIMCKG.PhysicalSweepEnergy
public import TFIMCKG.MagneticGapTest

/-! # Comparison of cut-sweep norm loss with the true centered parent energy
Centering is always with respect to the full Gibbs vector. The cut family is
never assumed to have a common fixed vector. The comparison fee is one
operator error per actual cell.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
variable {L r : ℕ}

theorem tfimGaussianGibbsVector_unit (b : Boundary) (K g : ℝ) :
    ‖tfimGaussianGibbsVector L b K g‖=1 := by
  change ‖gaussianVectorizeEquiv _ (gibbsSqrt _ _)‖=1
  rw [←orderedVectorSwap_gibbs,orderedVectorSwap.norm_map,orderedGibbsVector_norm]

theorem physicalMagneticRead_gibbs (b : Boundary) (K g : ℝ) (x : Site L) :
    physicalMagneticRead x (tfimGaussianGibbsVector L b K g)=
      gaussianVectorizeEquiv _ (pauliZ x * gibbsSqrt _ (hamiltonian_isHermitian L b K g)) := by
  let O := physicalMagneticRead x
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  let Ω := orderedGibbsVector Q hQ
  have hm : orderedParentCoordinateEquiv O = orderedMagneticSign x := orderedParentCoordinateEquiv.apply_symm_apply _
  let M := (Matrix.toEuclideanCLM (𝕜:=ℂ)).symm O
  have hop := orderedVectorSwap_act M Ω
  change orderedVectorSwap ((Matrix.toEuclideanCLM (𝕜:=ℂ)) (orderedParentCoordinateEquiv O) Ω) =
    ((Matrix.toEuclideanCLM (𝕜:=ℂ)) M) (orderedVectorSwap Ω) at hop
  rw [hm,StarAlgEquiv.apply_symm_apply] at hop
  exact hop.symm.trans (orderedMagneticSign_swap_apply hQ x)

theorem physicalMagneticRead_centered (b : Boundary) (K g : ℝ) (x : Site L) :
    let Ω := tfimGaussianGibbsVector L b K g
    inner ℂ Ω (physicalMagneticRead x Ω)=0 := by
  change inner ℂ _ (physicalMagneticRead x (tfimGaussianGibbsVector L b K g))=0
  rw [physicalMagneticRead_gibbs]
  exact tfimGaussianGibbsVector_inner_magnetic_left_zero L b K g x

private theorem normalized_full_energy (K g : ℝ) (b : Boundary) (hr : 0<r) (hL : r≤L)
    (k : ℝ) (Z : TFIMCellHilbert L) :
    (∑u : SpinCellLabel L r, (inner ℂ Z ((1-physicalCellUpdate hr hL u k (tfimSiteParent L b K g)) Z)).re) =
      k * (-(inner ℂ Z (tfimGaussianVectorGenerator L b K g Z)).re) := by
  let Q := fun u => physicalCellUpdate hr hL u k (tfimSiteParent L b K g)
  have hsum : (∑u, (1-Q u)) = (k:ℂ) • (-gaussianVectorGenerator (hamiltonian_isHermitian L b K g) (pauliProposals L)).toContinuousLinearMap := by
    simp only [Q,physicalCellUpdate,sub_sub_cancel]
    rw [← Finset.smul_sum,sum_physicalCellSum]
  calc
    _ = (inner ℂ Z ((∑u, (1-Q u)) Z)).re := by
      change (∑u,(inner ℂ Z ((1-Q u) Z)).re) = _
      simp only [sum_apply,inner_sum,Complex.re_sum]
    _ = k * (-(inner ℂ Z (tfimGaussianVectorGenerator L b K g Z)).re) := by
      rw [hsum]; change (inner ℂ Z ((k:ℂ) • (-(tfimGaussianVectorGenerator L b K g Z)))).re = _
      rw [inner_smul_right,inner_neg_right,Complex.re_ofReal_mul,Complex.neg_re]

/-- The true KMS gap controls the Gibbs-centered norm at the cut sweep
output via its actual loss, with additive error N η times the output norm
squared. Both the location of the centering and all constants are explicit. -/
theorem tfim_cut_sweep_true_rayleigh_at (K g B η : ℝ) (b : Boundary) (hr : 0<r) (hL : r≤L)
    (hB : 0<B) (c : List (List (SpinCellLabel L r))) (hnd : c.flatten.Nodup)
    (hall : ∀u : SpinCellLabel L r, u∈c.flatten)
    (h : ∀u : SpinCellLabel L r,
      let k := (B*(((2*r)^2:ℕ):ℝ))⁻¹
      let q := physicalCellUpdate hr hL u k (fun x => tfimSiteCutParent L b K g x r)
      let f := physicalCellUpdate hr hL u k (tfimSiteParent L b K g)
      0≤q ∧ ‖q‖≤1 ∧ ‖f-q‖≤η) (v : TFIMCellHilbert L) :
    let k := (B*(((2*r)^2:ℕ):ℝ))⁻¹
    let Ω := tfimGaussianGibbsVector L b K g
    let Z := tfimCutSweep b hr hL K g B c v
    k*tfimGaussianKMSGap L b K g*‖Z-(inner ℂ Ω Z) • Ω‖^2 ≤
      (((29^2+1:ℕ):ℝ))^2*(‖v‖^2-‖Z‖^2)+(Fintype.card (SpinCellLabel L r):ℝ)*η*‖Z‖^2 := by
  let k := (B*(((2*r)^2:ℕ):ℝ))⁻¹
  let Ω := tfimGaussianGibbsVector L b K g
  let Z := tfimCutSweep b hr hL K g B c v
  let z := Z-(inner ℂ Ω Z) • Ω
  let G := tfimGaussianVectorGenerator L b K g
  let q := fun u => physicalCellUpdate hr hL u k (fun x => tfimSiteCutParent L b K g x r)
  let f := fun u => physicalCellUpdate hr hL u k (tfimSiteParent L b K g)
  have hk : 0≤k := by dsimp [k]; positivity
  have hΩ : ‖Ω‖=1 := tfimGaussianGibbsVector_unit b K g
  have hz : inner ℂ Ω z=0 := by simp [z,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hΩ]
  have hG : G Ω=0 := by
    change gaussianVectorGenerator _ _ (gaussianVectorizeEquiv _ (gibbsSqrt _ _)) = 0
    rw [gaussianVectorGenerator_vec,gaussianDoubledGenerator_gibbsSqrt _ _ (pauliProposals_isHermitian L),map_zero]
  have hsym : G.IsSymmetric := gaussianVectorGenerator_isSymmetric _ _ (pauliProposals_isHermitian L)
  have hEz : inner ℂ z (G z) = inner ℂ Z (G Z) := by
    have hx : inner ℂ Ω (G Z)=0 := (hsym Ω Z).symm.trans (by rw [hG,inner_zero_left])
    simp [z,map_sub,map_smul,hG,inner_sub_left,inner_smul_left,hx]
  have hgap := (tfimGaussianKMSGap_characterization L b K g (hr.trans_le hL)).2.2.1 z hz
  rw [hEz] at hgap
  have hlocal (u) : (inner ℂ Z ((1-f u) Z)).re ≤ (inner ℂ Z ((1-q u) Z)).re + η*‖Z‖^2 := by
    have hd : ((1-f u) Z)-((1-q u) Z)=(q u-f u) Z := by change (Z-f u Z)-(Z-q u Z)=q u Z-f u Z; abel
    have hdiff := (norm_inner_le_norm (𝕜:=ℂ) Z ((q u-f u) Z)).trans
      (mul_le_mul_of_nonneg_left ((q u-f u).le_opNorm Z) (norm_nonneg _))
    have hn : ‖q u-f u‖ ≤ η := by rw [norm_sub_rev]; exact (h u).2.2
    have hh := (Complex.re_le_norm _).trans hdiff
    rw [←hd,inner_sub_right,Complex.sub_re] at hh
    have hh' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (norm_nonneg Z)) (norm_nonneg Z)
    nlinarith [hh.trans hh']
  have hdet := tfim_cut_sweep_energy_at K g B b hr hL c hnd hall (fun u => ⟨(h u).1,(h u).2.1⟩) v
  change (∑u,(inner ℂ Z ((1-q u) Z)).re) ≤ _ at hdet
  change k*tfimGaussianKMSGap L b K g*‖z‖^2 ≤ _
  calc
    _ ≤ k*(-(inner ℂ Z (G Z)).re) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgap hk
    _ = ∑u,(inner ℂ Z ((1-f u) Z)).re := (normalized_full_energy K g b hr hL k Z).symm
    _ ≤ ∑u,((inner ℂ Z ((1-q u) Z)).re+η*‖Z‖^2) := Finset.sum_le_sum fun u _ => hlocal u
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change _ ≤ (((29^2+1:ℕ):ℝ))^2*(‖v‖^2-‖Z‖^2)+(Fintype.card (SpinCellLabel L r):ℝ)*η*‖Z‖^2
      rw [mul_assoc (Fintype.card (SpinCellLabel L r):ℝ) η]
      exact add_le_add hdet le_rfl
end TFIMCKG
