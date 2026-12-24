module
public import TFIMCKG.RegionalClockSmoothing
public import TFIMCKG.TFIMFarFieldPropagation
public import TFIMCKG.SpinBallGrowth

/-! The cut in Appendix A §5.7 has width w = O((1+R)^4) in spatial
dimension two. Its *site count* is generally O((1+R)^8), not O((1+R)^4).
This correction to the displayed polynomial in the text is harmless:
both the smoothing constant and entropy budget are only linear in
the cut site count, hence polynomial, while the physical clock is
exponential in the fourth power. All estimates below use the size of
the actual compressed cut, including one equally large idle reference. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {s : Type*} [Fintype s] [DecidableEq s]

def spinInteriorStarEmbedding (S : Finset s) : SpinCutMatrix S →⋆ₐ[ℂ] SpinCutMatrix s :=
  (regionalMatrixReindex (spinRegisterSplit S).symm).toStarAlgHom.comp physicalIdleEmbedding

theorem spinInteriorStarEmbedding_injective (S : Finset s) : Function.Injective (spinInteriorStarEmbedding S) :=
  (regionalMatrixReindex (spinRegisterSplit S).symm).injective.comp physicalIdleEmbedding_injective

theorem cutActiveLabels_card_le {L : ℕ} (b : Boundary) (S : Finset (Site L)) :
    (cutActiveLabels b S).card≤5*S.card := by
  classical
  let F (x : Site L) := (Finset.univ : Finset (CutTermLabel L b)).filter (fun j=>x∈cutTermSupport j)
  have hmem {j : CutTermLabel L b} (hj : j∈cutActiveLabels b S) : cutTermSupport j ⊆ S := by
    cases j with
    | inl x=>simpa [cutActiveLabels,cutTermSupport] using hj
    | inr e=>simpa [cutActiveLabels,cutTermSupport] using hj
  have hs : cutActiveLabels b S⊆S.biUnion F := by
    intro j hj
    obtain ⟨x,hx⟩ := cutTermSupport_nonempty j
    exact Finset.mem_biUnion.mpr ⟨x,hmem hj hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  calc _ ≤ (S.biUnion F).card := Finset.card_le_card hs
       _ ≤ ∑ x∈S,(F x).card := Finset.card_biUnion_le
       _ ≤ ∑ _x∈S,5 := Finset.sum_le_sum fun x _=>card_cutTermLabel_incident b x
       _ = _ := by simp [mul_comm]

theorem spinInteriorHamiltonian_norm_le {L : ℕ} (b : Boundary) (K g : ℝ) (S : Finset (Site L)) :
    ‖spinInteriorHamiltonian (bonds L b) S K g‖≤5*(S.card:ℝ)*max |K| |g| := by
  rw [←activeHamiltonian_eq_interior]
  calc _ ≤ ∑ j∈cutActiveLabels b S, ‖cutTermMatrix K g j‖ := norm_sum_le _ _
       _ ≤ ∑ _j∈cutActiveLabels b S,max |K| |g| := Finset.sum_le_sum fun j _=>cutTerm_norm_le K g j
       _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast cutActiveLabels_card_le b S)
          ((abs_nonneg K).trans (le_max_left _ _))

theorem exists_regionalCompressedHamiltonian {L : ℕ} (b : Boundary) (K g : ℝ) (D : Finset (Site L)) :
    ∃P : SpinCutMatrix D,spinInteriorStarEmbedding D P=spinInteriorHamiltonian (bonds L b) D K g := by
  have hs := spinInterior_mem (bonds L b) D K g
  rw [←spinEmbedInterior_range] at hs
  exact hs

/-- Unique actual cut Hamiltonian on the small register H_D, not
the big matrix acting trivially off D. -/
def regionalCompressedHamiltonian {L : ℕ} (b : Boundary) (K g : ℝ) (D : Finset (Site L)) : SpinCutMatrix D :=
  Classical.choose (exists_regionalCompressedHamiltonian b K g D)

theorem regionalCompressedHamiltonian_embed {L : ℕ} (b : Boundary) (K g : ℝ) (D : Finset (Site L)) :
    spinInteriorStarEmbedding D (regionalCompressedHamiltonian b K g D)=spinInteriorHamiltonian (bonds L b) D K g :=
  Classical.choose_spec (exists_regionalCompressedHamiltonian b K g D)

theorem regionalCompressedHamiltonian_hermitian {L : ℕ} (b : Boundary) (K g : ℝ) (D : Finset (Site L)) :
    (regionalCompressedHamiltonian b K g D).IsHermitian := by
  apply spinInteriorStarEmbedding_injective D
  change spinInteriorStarEmbedding D (star _)=_
  rw [map_star,regionalCompressedHamiltonian_embed]
  exact (isHermitian_spinInteriorHamiltonian (bonds L b) D K g).eq

theorem regionalCompressedHamiltonian_norm_le {L : ℕ} (b : Boundary) (K g : ℝ) (D : Finset (Site L)) :
    ‖regionalCompressedHamiltonian b K g D‖≤5*(D.card:ℝ)*max |K| |g| := by
  rw [←NonUnitalStarAlgHom.norm_map (spinInteriorStarEmbedding D) (spinInteriorStarEmbedding_injective D),regionalCompressedHamiltonian_embed]
  exact spinInteriorHamiltonian_norm_le b K g D

/-- Both costs on H_D ⊗ H_D, the exact reference size in the paper.
Here M is max of the two signed TFIM couplings in absolute value. -/
theorem regionalCompressed_joint_costs {L : ℕ} (b : Boundary) (K g : ℝ) (D : Finset (Site L)) :
    let J := physicalIdleEmbedding (m:=SpinConfig D) (regionalCompressedHamiltonian b K g D)
    let M := max |K| |g|
    gaussianClockConstant J≤Real.exp 1*(1+(D.card:ℝ)*(Real.log 2+5*M)) ∧
    Real.log (Fintype.card (SpinConfig D×SpinConfig D):ℝ)+2*‖J‖≤(D.card:ℝ)*(2*Real.log 2+10*M) := by
  intro J M
  have hJ : ‖J‖≤5*(D.card:ℝ)*M := (NonUnitalStarAlgHom.norm_apply_le _ _).trans (regionalCompressedHamiltonian_norm_le b K g D)
  have hlog : Real.log (Fintype.card (SpinConfig D×SpinConfig D):ℝ)=2*((D.card:ℝ)*Real.log 2) := by
    simp only [SpinConfig,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow];ring
  rw [gaussianClockConstant,hlog]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [hJ]
  · linarith only [hJ]

/-- Explicit eighth-power bound with integer width coefficient. -/
theorem regional_cut_ball_volume {L : ℕ} (b : Boundary) (x : Site L) (R w M : ℕ)
    (hw : w≤M*(1+R)^4) : (spinLightConeBall b x (R+w)).card≤(3+2*M)^2*(1+R)^8 := by
  have hx : 1≤1+R := by omega
  have hr' : 1+R≤(1+R)^4 := le_self_pow₀ hx (by decide)
  have h1 : 1≤(1+R)^4 := hx.trans hr'
  have hr : R≤(1+R)^4 := (by omega : R≤1+R).trans hr'
  apply (card_spinLightConeBall_le_square b x (R+w)).trans
  calc (2*(R+w)+1)^2 ≤ ((3+2*M)*(1+R)^4)^2 := by
        apply Nat.pow_le_pow_left _ 2
        nlinarith only [hw,h1,hr]
       _ = _ := by ring
end TFIMCKG
