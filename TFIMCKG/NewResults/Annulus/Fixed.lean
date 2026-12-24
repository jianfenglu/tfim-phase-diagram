module

public import TFIMCKG.NewResults.Annulus.Hard

/-!
# Fixing one elongation before choosing meshes

Appendix J.8.1, L5292–5294. The predicate P can impose simultaneous
accuracy tests on any finite list of quantities converging at each
fixed b. No convergence rate in b is needed.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter

def fixedElbowBound (K g : ℝ) (T : ℕ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧
    ∀ᶠ b : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ [NeZero (T*b+b+T*b)],
      ρ ≤ elbowOddProbability (T*b) b M K g

theorem annularOddBound_iff (K g : ℝ) :
    AnnularOddBound K g ↔ ∃ T : ℕ, 2 ≤ T ∧ fixedElbowBound K g T := Iff.rfl

def smallArmTests (K g : ℝ) (T b M : ℕ) (ε : ℝ) : Prop :=
  ∀ [NeZero (T*b+b+T*b)] [NeZero (12*T*b)],
    elbowOddProbability (T*b) b M K g < ε ∧
    ∀ (z : CylinderVertex (12*T*b) (12*T*b)) (i : Fin 4),
      armTestFailure (T*b) b M z i K g < ε

theorem critical_smallArmTests_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) {T : ℕ} (hT : 2 ≤ T)
    (h : ¬ fixedElbowBound (tfimThermalCriticalCoupling g) g T)
    {ε : ℝ} (hε : 0 < ε) (P : ℕ → ℕ → Prop)
    (hP : ∀ᶠ b : ℕ in atTop, ∀ᶠ M : ℕ in atTop, P b M) :
    ∃ᶠ b : ℕ in atTop, ∃ᶠ M : ℕ in atTop,
      P b M ∧ smallArmTests (tfimThermalCriticalCoupling g) g T b M ε := by
  obtain ⟨η,hη,he⟩ := critical_elbow_arm_of_inputs hBG g hg (show 1 ≤ T by omega)
  contrapose! h
  refine ⟨min ε (η*ε^4),lt_min hε (by positivity),?_⟩
  filter_upwards [h,hP,eventually_ge_atTop 1] with b hh hp hb
  have hs : 4*(T*b+b+T*b)+4 ≤ 12*T*b := by
    rw [mul_assoc]
    have := Nat.mul_le_mul_right b hT
    omega
  filter_upwards [hh,hp,he b hb] with M hm hp' hm' inst
  apply le_of_not_gt
  intro hl
  apply hm hp'
  intro _ _
  obtain ⟨ho,hr⟩ := lt_min_iff.mp hl
  refine ⟨ho,fun z i => ?_⟩
  by_contra! h'
  have hu := h'.trans (armTestFailure_le _ _ _ z i
    (tfim_thermalCriticalCoupling_pos hg.le).le hg hs hs)
  have hq := (pow_le_pow_left₀ hε.le hu 4).trans ((hm' i).1.trans (hm' i).2)
  exact hr.not_ge ((le_inv_mul_iff₀ hη).mp hq)

/-- The diagonal witnesses can meet different mesh tests at every
accuracy. In particular they can satisfy errors below 1/(j+1). -/
theorem critical_arm_sequence_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) {T : ℕ} (hT : 2 ≤ T)
    (h : ¬ fixedElbowBound (tfimThermalCriticalCoupling g) g T)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ j, ∀ᶠ b : ℕ in atTop, ∀ᶠ M : ℕ in atTop, P j b M) :
    ∃ b M : ℕ → ℕ, Tendsto b atTop atTop ∧ Tendsto M atTop atTop ∧
      ∀ j, 1 ≤ b j ∧ P j (b j) (M j) ∧
        smallArmTests (tfimThermalCriticalCoupling g) g T (b j) (M j) (ε j) := by
  have hh (j : ℕ) := frequently_atTop.mp
    (critical_smallArmTests_of_inputs hBG g hg hT h (hε j) (P j) (hP j)) (j+1)
  choose b hb he using hh
  choose M hM hq using fun j => frequently_atTop.mp (he j) j
  refine ⟨b,M,tendsto_atTop_mono (fun j => le_trans (Nat.le_succ j) (hb j)) tendsto_id,
    tendsto_atTop_mono hM tendsto_id,fun j => ⟨?_,hq j⟩⟩
  exact le_trans (Nat.succ_pos j) (hb j)

end TFIMCKG
