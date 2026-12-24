module

public import TFIMCKG.NewResults.Surface.Critical
public import TFIMCKG.NewResults.Surface.Chord

/-!
# Physical interaction of two deleted seams

Appendix J.4 and J.8.2, L5076–5078 and L5298–5305. The time normalization
cancels in both log combinations. For the curvature use the chord over
the prescribed heights. For the seam cost use the periodic transfer
at the actual comparison length. The two proofs use the same moment
obstruction, before taking any spatial limit.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter Topology

def thermalSeamDeletionInteraction (K g : ℝ) (L d : ℕ) :=
  thermalCylinderLogZ K g K K L L + thermalCylinderLogZ K g K 0 L d +
    thermalCylinderLogZ K g K 0 L (L-d) - 2 * thermalCylinderLogZ K g K 0 L L

theorem seamDeletionInteraction_tendsto (K g : ℝ) (hg : 0 < g) {L d : ℕ} (hd : d ≤ L) :
    Tendsto (fun M => seamDeletionInteraction K g M L d) atTop
      (𝓝 (thermalSeamDeletionInteraction K g L d)) := by
  refine ((((cylinderLogZ_tendsto K g K K hg L L).add
    (cylinderLogZ_tendsto K g K 0 hg L d)).add
    (cylinderLogZ_tendsto K g K 0 hg L (L-d))).sub
    ((cylinderLogZ_tendsto K g K 0 hg L L).const_mul 2)).congr fun M => ?_
  rw [seamDeletionInteraction,Nat.cast_sub hd]
  ring

/-- The last inequality of (J.33) for all sufficiently large L/d. -/
theorem critical_thermalSeamDeletionInteraction_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ (A : ℕ) (c C : ℝ), 2 ≤ A ∧ 0 < c ∧ 0 < C ∧
      ∀ d L : ℕ, 1 ≤ d → A*d ≤ L →
        c * (L:ℝ) / d - C ≤ thermalSeamDeletionInteraction K g L d := by
  intro K
  obtain ⟨A,c,C,hA,hc,hC,hs⟩ := critical_seamDeletionInteraction_of_inputs hBG g hg
  refine ⟨A,c,C,hA,hc,hC,fun d L hd hl => ?_⟩
  have hdl : d ≤ L := (Nat.le_mul_of_pos_left d (by omega : 0 < A)).trans hl
  exact ge_of_tendsto (seamDeletionInteraction_tendsto K g hg hdl)
    ((hs d hd).mono fun _ h => h L hl)

/-- Finite spatial-length precursor to (J.16), in physical normalization. -/
theorem critical_thermal_free_curvature_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ (m : ℕ) (c C : ℝ), 5 ≤ m ∧ 0 < c ∧ 0 < C ∧
      ∀ d L : ℕ, 1 ≤ d → m*d ≤ L →
        c * (L:ℝ) / d - C ≤ thermalCylinderLogZ K g K 0 L d +
          thermalCylinderLogZ K g K 0 L ((2*m+1)*d) -
            2 * thermalCylinderLogZ K g K 0 L ((m+1)*d) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨m,c,C,hm,hc,hC,ha⟩ := critical_affine_error_of_inputs hBG g hg
  refine ⟨m,c,C,hm,hc,hC,fun d L hd hl => ?_⟩
  refine ge_of_tendsto (((cylinderLogZ_tendsto K g K 0 hg L d).add
    (cylinderLogZ_tendsto K g K 0 hg L ((2*m+1)*d))).sub
    ((cylinderLogZ_tendsto K g K 0 hg L ((m+1)*d)).const_mul 2)) ?_
  filter_upwards [ha d hd] with M hM
  obtain ⟨β,hβ⟩ := cylinderLogZ_free_chord hK g M L hd (by omega : 1 ≤ m)
  simp only [zero_add,one_mul] at hβ
  refine (hM L hl _ β hβ).trans_eq ?_
  push_cast
  ring

theorem seamDeletionInteraction_nonneg {K : ℝ} (hK : 0 ≤ K) (g : ℝ) (M : ℕ)
    {L d : ℕ} (hd : 1 ≤ d) (hdL : d < L) : 0 ≤ seamDeletionInteraction K g M L d := by
  obtain ⟨S⟩ := exists_cylinderSpectrum hK g K L M
  have he := seamDeletionInteraction_dominates S hd (le_refl d) hdL.le hdL
  exact he.1.trans he.2

/-- A single aspect cutoff makes the normalized switch probability
arbitrarily small. It is chosen before d, the mesh and the torus size. -/
theorem critical_seam_switch_cost_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) {ε : ℝ} (hε : 0 < ε) :
    let K := tfimThermalCriticalCoupling g
    ∃ A : ℕ, 5 ≤ A ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ M in atTop, ∀ L : ℕ, A*d ≤ L →
      Real.exp (-seamDeletionInteraction K g M L d) < ε := by
  intro K
  obtain ⟨B,c,C,_,hc,_,hs⟩ := critical_seamDeletionInteraction_of_inputs hBG g hg
  obtain ⟨a,ha⟩ := exists_nat_gt ((C-Real.log ε)/c)
  let A := max 5 (max a B)
  refine ⟨A,le_max_left _ _,fun d hd => ?_⟩
  filter_upwards [hs d hd] with M hM L hl
  have h₁ : a*d ≤ L := (Nat.mul_le_mul_right _ (by unfold A; omega)).trans hl
  have h₂ : B*d ≤ L := (Nat.mul_le_mul_right _ (by unfold A; omega)).trans hl
  have he : (a:ℝ) ≤ L / (d:ℝ) := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h₁)
  have ht := (div_lt_iff₀' hc).mp (ha.trans_le he)
  rw [← mul_div_assoc] at ht
  exact (Real.exp_lt_exp.mpr (by linarith only [ht,hM L h₂] :
    -seamDeletionInteraction K g M L d < Real.log ε)).trans_eq (Real.exp_log hε)

end TFIMCKG
