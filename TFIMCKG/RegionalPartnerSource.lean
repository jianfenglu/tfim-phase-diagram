module
public import TFIMCKG.ModularTanhCut
public import TFIMCKG.EntropyKrausDressing
public import TFIMCKG.SpinCutPropagation

/-! The literal left multiplication partner m_L in Appendix A:
its Gibbs dressing, local physical norm, and finite-range transfer. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The Hamiltonian-dependent, sech-smoothed source from (5.5), dressed
on the physical left by the normalized Gibbs fourth root. -/
def entropyPartnerLeftSource {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (O : Matrix n n ℂ) :=
  entropyKrausConjugate (entropyGibbsFourthUnit Q hQ)
    (bohrMultiplier hQ gaussianParentBohrTimeMultiplier O)

theorem entropyPartnerLeftSource_eq_tanh {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (O : Matrix n n ℂ) :
    entropyPartnerLeftSource hQ O = (1/2:ℂ) • (O - bohrMultiplier hQ (fun ω => (Real.tanh (ω/4):ℂ)) O) := by
  let R := entropyGibbsFourthUnit Q hQ
  let F := bohrMultiplier hQ gaussianParentBohrTimeMultiplier O
  let B := (1/2:ℂ) • (O-bohrMultiplier hQ (fun ω => (Real.tanh (ω/4):ℂ)) O)
  have h : B*(R:Matrix n n ℂ)=(R:Matrix n n ℂ)*F := gaussian_right_loss_fourthRoot hQ O
  change (R : Matrix n n ℂ)*F*(↑R⁻¹ : Matrix n n ℂ) = B
  have hi : (R:Matrix n n ℂ)*(↑R⁻¹ : Matrix n n ℂ)=1 := R.val_inv
  rw [← h,mul_assoc,hi,mul_one]

set_option maxHeartbeats 1200000 in
theorem norm_entropyPartnerLeftSource {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (O : Matrix n n ℂ) :
    ‖entropyPartnerLeftSource hQ O‖ ≤ (‖O‖+‖Q*O-O*Q‖/4)/2 := by
  rw [entropyPartnerLeftSource_eq_tanh,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  let F := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4):ℂ)) O
  change 1/2*‖O-F‖ ≤ _
  have hf : ‖F‖ ≤ ‖Q*O-O*Q‖/4 := modularTanh_norm_le_commutator hQ O
  calc
    _ ≤ (1/2:ℝ)*(‖O‖+‖Q*O-O*Q‖/4) := mul_le_mul_of_nonneg_left ((norm_sub_le O F).trans (add_le_add (le_refl _) hf)) (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
/-- A cut of the local source O and of its commutator's Hamiltonian orbit
gives a cut for the *Gibbs-dressed* partner m_L, without a condition number. -/
theorem entropyPartnerLeftSource_cut {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (O V : Matrix n n ℂ) {x D ν θ : ℝ}
    (hD : 0≤D) (hν : 0≤ν) (hθ0 : 0≤θ) (hθ1 : θ≤1) (hκ : θ*ν<2*Real.pi)
    (ht : ∀ u, ‖heisenbergTime Q (Q*O-O*Q) u - heisenbergTime R (R*V-V*R) u‖ ≤
      D*min 1 (Real.exp (-x+ν*|u|))) :
    ‖entropyPartnerLeftSource hQ O - entropyPartnerLeftSource hR V‖ ≤
      (‖O-V‖ + (sechExpMoment (θ*ν))^2*D*Real.exp (-θ*x))/2 := by
  let F := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4):ℂ)) O
  let G := bohrMultiplier hR (fun ω => (Real.tanh (ω/4):ℂ)) V
  rw [entropyPartnerLeftSource_eq_tanh,entropyPartnerLeftSource_eq_tanh,← smul_sub,norm_smul,
    norm_div,norm_one,Complex.norm_ofNat]
  have he : (O-F)-(V-G)=(O-V)-(F-G) := by abel
  change 1/2*‖(O-F)-(V-G)‖ ≤ _
  rw [he]
  have hb : ‖F-G‖ ≤ (sechExpMoment (θ*ν))^2*D*Real.exp (-θ*x) := modularTanh_cut_of_commutator_history hQ hR O V hD hν hθ0 hθ1 hκ ht
  calc
    _ ≤ (1/2:ℝ)*(‖O-V‖+(sechExpMoment (θ*ν))^2*D*Real.exp (-θ*x)) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le (O-V) (F-G)).trans (add_le_add (le_refl _) hb)) (by norm_num)
    _ = _ := by ring

/-- Every Hamiltonian term which can contribute to a commutator with an
arbitrary operator supported on S touches S. Count such terms through sites. -/
theorem tfim_local_commutator_norm (L : ℕ) (b : Boundary) (K g : ℝ) (S : Finset (Site L))
    (O : SpinCutMatrix (Site L)) (hO : O ∈ spinCutAlgebra (S : Set (Site L))) :
    ‖hamiltonian L b K g*O - O*hamiltonian L b K g‖ ≤ 10*(S.card:ℝ)*(max |K| |g|)*‖O‖ := by
  classical
  let F (x : Site L) := (Finset.univ : Finset (CutTermLabel L b)).filter (fun i => x ∈ cutTermSupport i)
  let U := S.biUnion F
  let J := cutTermMatrix (L:=L) (b:=b) K g
  let M := max |K| |g|
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  have hsum : (∑ i, J i) = hamiltonian L b K g := by
    rw [hamiltonian_eq_spinCut_sum,Fintype.sum_sum_type]
    dsimp only [J,cutTermMatrix]
    rw [add_comm]
    congr 1
    exact (Finset.sum_attach (bonds L b) (cutBondTerm K)).symm.symm
  have hcard : U.card ≤ 5*S.card := by
    calc
      _ ≤ ∑ x ∈ S, (F x).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, 5 := Finset.sum_le_sum fun x _ => card_cutTermLabel_incident b x
      _ = _ := by simp [mul_comm]
  have hzero (i : CutTermLabel L b) (hi : i ∉ U) : J i*O-O*J i = 0 := by
    have hd : Disjoint (cutTermSupport i : Set (Site L)) (S : Set (Site L)) := by
      apply Set.disjoint_left.mpr
      intro x hx hs
      apply hi
      exact Finset.mem_biUnion.mpr ⟨x,hs,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    exact sub_eq_zero.mpr (commute_of_spinCutAlgebra_disjoint hd (cutTerm_mem_support K g i) hO).eq
  have he : hamiltonian L b K g*O-O*hamiltonian L b K g =
      ∑ i ∈ U, (J i*O-O*J i) := by
    rw [← hsum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.subset_univ U) (fun i _ hi => hzero i hi)).symm
  have hterm (i : CutTermLabel L b) : ‖J i*O-O*J i‖ ≤ 2*M*‖O‖ := by
    apply (norm_sub_le _ _).trans
    apply (add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (cutTerm_norm_le K g i) (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (cutTerm_norm_le K g i) (norm_nonneg _)))).trans_eq
    ring
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ U, (2*M*‖O‖) := Finset.sum_le_sum fun i _ => hterm i
    _ = (U.card : ℝ)*(2*M*‖O‖) := by simp
    _ ≤ (5*(S.card:ℝ))*(2*M*‖O‖) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

/-- Physical norm of m_L for any exactly S-supported input, for both lattice
boundary conditions. The coefficient is linear in |S|, not the total volume. -/
theorem tfim_entropyPartnerLeftSource_local_norm (L : ℕ) (b : Boundary) (K g : ℝ)
    (S : Finset (Site L)) (O : SpinCutMatrix (Site L)) (hO : O ∈ spinCutAlgebra (S : Set (Site L))) :
    ‖entropyPartnerLeftSource (hamiltonian_isHermitian L b K g) O‖ ≤
      (1/2 + (5/4:ℝ)*(S.card:ℝ)*(max |K| |g|))*‖O‖ := by
  apply (norm_entropyPartnerLeftSource _ _).trans
  linarith [tfim_local_commutator_norm L b K g S O hO]

end TFIMCKG
