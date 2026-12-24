module
public import TFIMCKG.ExteriorFarPairedGeometry

/-! Actual separate-copy central cut in the TFIM, for an arbitrary
central operator on both qubits per site and arbitrary-strength Hermitian
far tilt. Crossing coefficients come only from the two couplings of the
original physical model. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def exteriorFarPairedMultiplierLinear (l : Bool) :
    SpinCutMatrix ι→ₗ[ℂ]SpinCutMatrix (ι×Bool) where
  toFun := exteriorFarPairedMultiplier l
  map_add' A B := by
    cases l <;> simp [exteriorFarPairedMultiplier,Matrix.transpose_add,
      Matrix.kronecker_add,Matrix.add_kronecker]
  map_smul' c A := by
    cases l <;> simp [exteriorFarPairedMultiplier,Matrix.transpose_smul,
      Matrix.kronecker_smul,Matrix.smul_kronecker]

theorem exterior_far_paired_multiplier_hermitian (l : Bool) {A : SpinCutMatrix ι}
    (hA : A.IsHermitian) : (exteriorFarPairedMultiplier l A).IsHermitian := by
  unfold exteriorFarPairedMultiplier
  apply physicalEmbedding_hermitian (regionalMatrixReindex (physicalDoubledRegister ι)).symm.toStarAlgHom
  cases l
  · change (Aᵀ⊗ₖ(1:SpinCutMatrix ι))ᴴ=Aᵀ⊗ₖ(1:SpinCutMatrix ι)
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hA.transpose.eq]
  · change ((1:SpinCutMatrix ι)⊗ₖA)ᴴ=(1:SpinCutMatrix ι)⊗ₖA
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hA.eq]

theorem exterior_far_paired_compl (S : Finset ι) :
    excitationPairedSet Sᶜ=(excitationPairedSet S)ᶜ := by
  ext x
  simp [excitationPairedSet]

private theorem exterior_far_crossing_matrix_sum {L : ℕ} (b : Boundary) (K g : ℝ)
    (S : Finset (Site L)) :
    (∑ i∈cutCrossingLabels b S,cutTermMatrix K g i)=
      ∑ e∈spinCrossingBonds (bonds L b) S,cutBondTerm K e := by
  simp only [cutCrossingLabels,Finset.sum_disjSum,Finset.sum_empty,zero_add,cutTermMatrix]
  apply Finset.sum_subtype_of_mem (cutBondTerm K)
  intro _ he
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1

private theorem exterior_far_active_support_subset {L : ℕ} (b : Boundary)
    (S : Finset (Site L)) (i : CutTermLabel L b) (hi : i∈cutActiveLabels b S) :
    cutTermSupport i⊆S := by
  cases i with
  | inl x =>
    change {x}⊆S
    simpa only [Finset.singleton_subset_iff] using Finset.inl_mem_disjSum.mp hi
  | inr e =>
    change e.val⊆S
    exact (Finset.mem_filter.mp (Finset.mem_subtype.mp (Finset.inr_mem_disjSum.mp hi))).2

set_option maxHeartbeats 1800000 in
theorem exterior_far_tfim_real_time_central_cut {L : ℕ} (b : Boundary)
    (K g : ℝ) (l : Bool) (x : Site L) (r R : ℕ) (hr : r≤R)
    (O : SpinCutMatrix (Site L×Bool)) (F : SpinCutMatrix (Site L))
    (hF : F.IsHermitian) (t : ℝ) :
    let B := spinLightConeBall b x r
    let S := spinLightConeBall b x R
    O∈spinCutAlgebra (excitationPairedSet B:Set (Site L×Bool)) →
    F∈spinCutAlgebra ((S:Set (Site L))ᶜ) →
    let E := exteriorFarPairedMultiplier l
    let Q := E (hamiltonian L b K g+F)
    let H := E (spinInteriorHamiltonian (bonds L b) S K g)
    let P := heisenbergTime H O t
    let M := max |K| |g|
    P∈spinCutAlgebra (excitationPairedSet S:Set (Site L×Bool)) ∧
    ‖heisenbergTime Q O t-P‖≤
      |t| *(5*(B.card:ℝ)*(2*M*‖O‖)*
        Real.exp ((10*(2*M)*Real.exp 1)*|t|-((R-1-r:ℕ):ℝ))) := by
  intro B S hO hFs E Q H P M
  let f := exteriorFarPairedMultiplierLinear (ι:=Site L) l
  have hf (A : SpinCutMatrix (Site L)) : f A=E A := rfl
  let D (j : CutTermLabel L b) := E (cutTermMatrix K g j)
  let Z (j : CutTermLabel L b) := excitationPairedSet (cutTermSupport j)
  let I := cutActiveLabels b S
  let C := cutCrossingLabels b S
  let S₁ := excitationPairedSet S
  let B₁ := excitationPairedSet B
  let d (j : CutTermLabel L b) := (exteriorFarShiftedLabelDistance x r R j:ℝ)
  let F₁ := E (spinExteriorHamiltonian (bonds L b) S K g+F)
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left ..)
  have hBH : B₁⊆S₁ := exterior_far_paired_support_subset (by
    intro y hy
    exact (mem_spinLightConeBall_iff_dist b x y R).mpr
      (((mem_spinLightConeBall_iff_dist b x y r).mp hy).trans_le hr))
  have hFH : F₁∈spinCutAlgebra ((S₁:Set (Site L×Bool))ᶜ) := by
    have h : spinExteriorHamiltonian (bonds L b) S K g+F∈
        spinCutAlgebra (↑(Sᶜ):Set (Site L)) := by
      have hfOut : F∈spinCutAlgebra (↑(Sᶜ):Set (Site L)) := by
        simpa only [Finset.coe_compl] using hFs
      exact (spinCutAlgebra (↑(Sᶜ):Set (Site L))).add_mem (spinExterior_mem (bonds L b) S K g) hfOut
    have hp := exterior_far_paired_multiplier_supported l Sᶜ h
    simpa only [exterior_far_paired_compl,Finset.coe_compl] using hp
  have hAct : spinActiveHamiltonian I D=H := by
    have h := congrArg f (activeHamiltonian_eq_interior b K g S)
    change f (∑i∈I,cutTermMatrix K g i)=f (spinInteriorHamiltonian (bonds L b) S K g) at h
    rw [map_sum] at h
    simpa only [hf,spinActiveHamiltonian,D,H] using h
  have hSplit : Q-spinActiveHamiltonian I D=(∑i∈C,D i)+F₁ := by
    rw [hAct]
    have h0 : hamiltonian L b K g+F-spinInteriorHamiltonian (bonds L b) S K g=
        (∑i∈C,cutTermMatrix K g i)+(spinExteriorHamiltonian (bonds L b) S K g+F) := by
      have h := hamiltonian_sub_spinInterior L b K g S
      rw [←exterior_far_crossing_matrix_sum b K g S] at h
      rw [add_sub_right_comm,h,add_assoc]
    have hc : f (∑i∈C,cutTermMatrix K g i)=∑i∈C,D i := map_sum f _ _
    have hh := congrArg f h0
    calc
      Q-H = f (hamiltonian L b K g+F-spinInteriorHamiltonian (bonds L b) S K g) :=
        (map_sub f _ _).symm
      _ = _ := hh
      _ = _ := by rw [map_add f,hc]; rfl
  have hQ := exterior_far_paired_multiplier_hermitian l ((hamiltonian_isHermitian L b K g).add hF)
  have hh := exterior_far_central_lightCone Q F₁ O hQ I C B₁ S₁ hBH Z D
    (fun i=>exterior_far_paired_multiplier_supported l _ (cutTerm_mem_support K g i))
    (fun i=>exterior_far_paired_multiplier_hermitian l (cutTerm_isHermitian K g i))
    (fun i hi=>exterior_far_paired_support_subset (exterior_far_active_support_subset b S i hi))
    hO hFH M hM
    (fun i=>(exterior_far_paired_multiplier_norm l _).trans (cutTerm_norm_le K g i))
    10 (exterior_far_label_overlap b I) d
    (fun i hi=>by unfold d; exact_mod_cast exterior_far_label_zero_of_central b x r R i hi)
    (fun i j hj=>by unfold d; exact_mod_cast exterior_far_label_step b x r R i j (Finset.mem_filter.mp hj).2)
    ((R-1-r:ℕ):ℝ) (fun i hi=>by unfold d; exact_mod_cast exterior_far_label_crossing b x r R i hi)
    hSplit t
  simp only [hAct] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hcount : ((Finset.univ.filter (fun i=>¬Disjoint B₁ (Z i))).card:ℝ)≤5*B.card := by
    have h := exterior_far_label_initial_count b B
    exact_mod_cast h.trans_eq (Nat.mul_comm ..)
  norm_num only [Nat.cast_ofNat]
  gcongr

end TFIMCKG
