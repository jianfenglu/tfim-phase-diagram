module
public import TFIMCKG.ExteriorFarTFIMCentralCut
public import TFIMCKG.ExteriorFarInverseHistory

/-! A true distant left/right history bound for an arbitrary doubled
central observation, uniformly in the norm of the exterior modification.
The clipped light cone is deliberately slowed down before Fourier
integration, so its time growth can be made strictly less than 2π. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator

theorem exterior_far_clip_velocity (x θ : ℝ) (hθ : 0≤θ) (hθ₁ : θ≤1) :
    min 1 (Real.exp x)≤Real.exp (θ*x) := by
  by_cases hx : 0≤x
  · exact (min_le_left _ _).trans (Real.one_le_exp (mul_nonneg hθ hx))
  · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hθ₁) (neg_nonneg.mpr (le_of_not_ge hx))]))

set_option maxHeartbeats 1300000 in
theorem exterior_far_tfim_history_commutator {L : ℕ} (b : Boundary)
    (K g : ℝ) (l : Bool) (x : Site L) (r R : ℕ) (hr : r≤R)
    (O O₀ : SpinCutMatrix (Site L×Bool)) (F A : SpinCutMatrix (Site L))
    (Y : Finset (Site L)) (hF : F.IsHermitian)
    (d θ : ℝ) (hd : ‖O-O₀‖≤d) (hθ : 0≤θ) (hθ₁ : θ≤1)
    (t : ℝ) :
    let B := spinLightConeBall b x r
    let S := spinLightConeBall b x R
    O₀∈spinCutAlgebra (excitationPairedSet B:Set (Site L×Bool)) →
    F∈spinCutAlgebra ((S:Set (Site L))ᶜ) →
    A∈spinCutAlgebra (Y:Set (Site L)) → Disjoint S Y →
    let Q := hamiltonian L b K g+F
    let E := exteriorFarPairedMultiplier (ι:=Site L) l
    let U := exteriorLRPairedMap (Site L)
    let D := U O
    let Hist := exteriorMultiplier l (heisenbergTime Q A t)
    let M := max |K| |g|
    let k := (2+10*(B.card:ℝ)*M)*‖O₀‖
    let ν := 1+10*(2*M)*Real.exp 1
    let Δ := ((R-1-r:ℕ):ℝ)
    ‖D*Hist-Hist*D‖≤2*‖A‖*(d+(k*Real.exp (-θ*Δ))*Real.exp ((θ*ν)*|t|)) := by
  intro B S hO hFs hA hSY Q E U D Hist M k ν Δ
  let t₁ := if l then t else -t
  have ht : |t₁|=|t| := by cases l <;> simp [t₁]
  let Q₁ := E Q
  let C := E (spinInteriorHamiltonian (bonds L b) S K g)
  let P := heisenbergTime C O₀ (-t₁)
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left ..)
  have hk : 0≤k := by unfold k; positivity
  have hQ₁ : Q₁.IsHermitian := exterior_far_paired_multiplier_hermitian l
    ((hamiltonian_isHermitian L b K g).add hF)
  have hC : C.IsHermitian := exterior_far_paired_multiplier_hermitian l
    (isHermitian_spinInteriorHamiltonian (bonds L b) S K g)
  obtain ⟨hP,hError⟩ := exterior_far_tfim_real_time_central_cut b K g l x r R hr O₀ F hF (-t₁) hO hFs
  have hShort : ‖heisenbergTime Q₁ O₀ (-t₁)-P‖≤2*‖O₀‖ := by
    calc
      _ ≤ ‖heisenbergTime Q₁ O₀ (-t₁)‖+‖P‖ := norm_sub_le ..
      _ = _ := by unfold P; rw [norm_heisenbergTime_spectral _ _ hQ₁,
        norm_heisenbergTime_spectral _ _ hC]; ring
  have hbase : 5*(B.card:ℝ)*(2*M*‖O₀‖)≤k := by
    unfold k
    nlinarith only [norm_nonneg O₀]
  have hcut : ‖heisenbergTime Q₁ O₀ (-t₁)-P‖≤k*min 1 (Real.exp (-Δ+ν*|t|)) := by
    rw [mul_min_of_nonneg _ _ hk,mul_one]
    apply le_min
    · apply hShort.trans
      have hp := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) B.card) hM) (norm_nonneg O₀)
      unfold k
      nlinarith only [hp]
    · have hcoef : 0≤5*(B.card:ℝ)*(2*M*‖O₀‖) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg (by norm_num) hM) (norm_nonneg _))
      have hh := hError
      simp only [abs_neg,ht] at hh
      apply hh.trans
      calc
        _ ≤ Real.exp |t| *(k*Real.exp ((10*(2*M)*Real.exp 1)*|t|-Δ)) :=
          mul_le_mul (by linarith only [Real.add_one_le_exp |t|])
            (mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le)
            (mul_nonneg hcoef (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = _ := by
          rw [mul_left_comm,←Real.exp_add]
          unfold ν
          congr 2
          ring
  have hcuts : ‖heisenbergTime Q₁ O₀ (-t₁)-P‖≤
      (k*Real.exp (-θ*Δ))*Real.exp ((θ*ν)*|t|) := by
    apply hcut.trans
    calc
      _ ≤ k*Real.exp (θ*(-Δ+ν*|t|)) :=
        mul_le_mul_of_nonneg_left (exterior_far_clip_velocity _ θ hθ hθ₁) hk
      _ = _ := by
        change k*Real.exp (θ*(-Δ+ν*|t|))=(k*Real.exp (-θ*Δ))*Real.exp ((θ*ν)*|t|)
        rw [show θ*(-Δ+ν*|t|)=(-θ*Δ)+(θ*ν)*|t| by ring,Real.exp_add] <;> ring
  have hPdis : Disjoint (excitationPairedSet S) (excitationPairedSet Y) :=
    (exterior_far_paired_finset_disjoint S Y).mpr hSY
  have hc := commute_of_spinCutAlgebra_disjoint (Finset.disjoint_coe.mpr hPdis)
    hP (exterior_far_paired_multiplier_supported l Y hA)
  have hmain := exterior_far_comm_from_inverse_cut hQ₁ O O₀ (E A) P t₁ d _
    hc hd hcuts
  have hHist : Hist=U (heisenbergTime Q₁ (E A) t₁) := by
    unfold Hist
    rw [←exterior_far_paired_multiplier_eq,exterior_far_paired_history_exact]
  rw [hHist]
  change ‖U O*U (heisenbergTime Q₁ (E A) t₁)-U (heisenbergTime Q₁ (E A) t₁)*U O‖≤_
  rw [←map_mul U,←map_mul U,←map_sub U,exterior_lr_pairedMap_norm]
  apply hmain.trans
  have hnorm := exterior_far_paired_multiplier_norm l A
  have hdn := (norm_nonneg _).trans hd
  have hpay : 0≤d+(k*Real.exp (-θ*Δ))*Real.exp ((θ*ν)*|t|) :=
    add_nonneg hdn (mul_nonneg (mul_nonneg hk (Real.exp_pos _).le) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num)) hpay

end TFIMCKG
