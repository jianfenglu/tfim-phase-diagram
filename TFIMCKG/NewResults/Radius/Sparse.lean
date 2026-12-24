module

public import TFIMCKG.NewResults.Radius.Attach
public import TFIMCKG.NewResults.Annulus.Fixed

/-!
# Choosing the shells at deterministic radii

Appendix J.9.4, L5400–5411. The two inputs concern an isolated elbow
and the ordinary single parity graph on the torus. A bad exit is
counted only on failure to weld. In particular no assertion about
absence of an infinite component is made.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter

/-- Tightness of the parity reach from each fixed disk on failure to weld. -/
def boxExitBound (K g : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ s : ℕ, r ≤ s ∧
    ∀ᶠ h : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ [NeZero h] [NeZero (h*k)]
      (z : CylinderVertex h (h*k)) (A B : Set (CylinderVertex h (h*k))),
      ChartArm z A → ChartArm z B → boxExitFailure K g M z A B r s ≤ ε

variable {K g ρ ε : ℝ} {k T : ℕ}

theorem fixedElbowBound.small (h : fixedElbowBound K g T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
      ∀ [NeZero (T*b+b+T*b)], ρ ≤ elbowOddProbability (T*b) b M K g := by
  obtain ⟨p,hp,ht⟩ := h
  refine ⟨min p 1,lt_min hp one_pos,min_le_right _ _,?_⟩
  filter_upwards [ht] with b hb
  filter_upwards [hb] with M hm _
  exact (min_le_left _ _).trans hm

/-- At each step choose the first exit radius, then the donor, then
a last exit radius. All choices precede the height and mesh thresholds. -/
theorem boxExitBound.sparse (he : boxExitBound K g)
    (hK : 0 ≤ K) (hg : 0 < g) (hT : 2 ≤ T)
    (hb : ∀ᶠ b : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
      ∀ [NeZero (T*b+b+T*b)], ρ ≤ elbowOddProbability (T*b) b M K g)
    (hk : 1 ≤ k) (hε : 0 < ε) (ℓ : ℕ) :
    ∃ r : ℕ, ∀ᶠ h : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ [NeZero h] [NeZero (h*k)]
      (z : CylinderVertex h (h*k)) (A B : Set (CylinderVertex h (h*k))),
      ChartArm z A → ChartArm z B →
      ∃ L : ShellArray K g ρ M ℓ z, L.inBox r ∧ L.exitFailure A B ≤ 2*ℓ*ε := by
  induction ℓ with
  | zero =>
    refine ⟨0, Eventually.of_forall fun h => Eventually.of_forall fun M _ _ z A B _ _ =>
      ⟨.empty K g ρ M z,fun i => i.elim0,?_⟩⟩
    simp [ShellArray.exitFailure_empty]
  | succ ℓ ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨u,hru,hu⟩ := he k hk r ε hε
    obtain ⟨b,⟨ht,hb₁⟩,hub⟩ := ((hb.and (eventually_ge_atTop 1)).and
      (eventually_ge_atTop u)).exists
    have ha : b ≤ T*b := Nat.le_mul_of_pos_left _ (by omega)
    have h₁ : u ≤ T*b := hub.trans ha
    obtain ⟨s,hbs,hs⟩ := he k hk (T*b+b+T*b) ε hε
    have : NeZero (T*b+b+T*b) := ⟨by omega⟩
    refine ⟨s,?_⟩
    filter_upwards [hr,hu,hs,eventually_ge_atTop (4*s+4)] with h h₀ h₂ h₃ hw
    have hn : 4*s+4 ≤ h*k := hw.trans (Nat.le_mul_of_pos_right _ hk)
    filter_upwards [h₀,h₂,h₃,ht] with M hm hi ho ht' _ _ z A B hA hB
    obtain ⟨L,hL,hl⟩ := hm z A B hA hB
    have hd := shellBias_of_elbowOdd (T*b) b M z hK hg (hb₁.trans ha)
      (by omega) (by omega) ht'
    have hra := hru.trans h₁
    refine ⟨L.extend hL hra hbs hw hn hd,
      L.inBox_extend hL hra hbs hw hn hd (by omega),?_⟩
    have hcost := L.exitFailure_extend hL hra hbs hw hn hd A B hK hg h₁
    refine hcost.trans ((add_le_add (add_le_add hl (hi z A B hA hB))
      (ho z A B hA hB)).trans_eq ?_)
    push_cast
    ring

theorem boxExitBound.shells (he : boxExitBound K g)
    (hK : 0 ≤ K) (hg : 0 < g) (hd : AnnularOddBound K g) : ShellExitBound K g := by
  obtain ⟨T,hT,ht⟩ := (annularOddBound_iff _ _).mp hd
  obtain ⟨ρ,hρ,hρ₁,hb⟩ := ht.small
  intro k hk
  refine ⟨ρ,hρ,hρ₁,fun ℓ ε hε => ?_⟩
  have ht' : (0:ℝ) < 2*ℓ+1 := by positivity
  obtain ⟨r,hr⟩ := he.sparse hK hg hT hb hk (div_pos hε ht') ℓ
  filter_upwards [hr] with h hh
  filter_upwards [hh] with M hm _ _ z A B hA hB
  obtain ⟨L,_,hL⟩ := hm z A B hA hB
  refine ⟨L,hL.trans ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ ht').mpr
  linarith only [hε]

theorem rod_polynomial_gap_of_annulus_and_exits_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g)
    (hd : AnnularOddBound (tfimThermalCriticalCoupling g) g)
    (he : boxExitBound (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg :=
  rod_polynomial_gap_of_shells_of_inputs hBG hDSS g hg
    (he.shells (tfim_thermalCriticalCoupling_pos hg.le).le hg hd)

end TFIMCKG
