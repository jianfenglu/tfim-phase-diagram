module

public import TFIMCKG.NewResults.Transfer.Aspect
public import TFIMCKG.NewResults.Transfer.Reciprocal
public import TFIMCKG.NewResults.Transfer.Perron
public import TFIMCKG.NewResults.Walls.Reduction

/-!
# Applying the finite pressure argument on a common mesh

It is enough to control the h-step nonprincipal spectrum of each periodic
column and approximate the interactions by a common slope per width.
Both estimates can be restricted to heights between a threshold and L.
-/

@[expose] public noncomputable section
namespace TFIMCKG

/-- Uniform margin from one and total mass at length h, omitting the
Perron mode. The transverse height is h and the mesh has M+1 slots. -/
def PeriodicModes (K g : ℝ) (M h : ℕ) (q T : ℝ) : Prop :=
  ∃ S : TransferSpectrum (cylinderTransfer K g K h M),
    (∀ i, S.ratio i ^ h ≤ q) ∧ (∑ i, S.ratio i ^ h) ≤ T

def StripSlopes (K g : ℝ) (M L H : ℕ) (C : ℝ) : Prop :=
  ∃ ξ : ℕ → ℝ, (∀ w, 1 ≤ w → w ≤ L → 0 ≤ ξ w ∧ ξ w ≤ K) ∧
    ∀ h, 3 ≤ h → H ≤ h → h ≤ L → ∀ w, 1 ≤ w → w ≤ L →
      |stripInteraction K g M w h - h * ξ w| ≤ C * (1 + (w : ℝ) / h)

variable {K g C q T : ℝ}

theorem exists_stripWallBound_of_inputs (hK : 0 ≤ K) (hg : 0 < g)
    (hC : 0 ≤ C) (hq₀ : 0 ≤ q) (hq : q < 1) (hT : 0 ≤ T) (H : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L M, StripSlopes K g M L H C →
      (∀ h, 3 ≤ h → H ≤ h → h ≤ L → PeriodicModes K g M h q T) →
      StripWallBound L K g M D := by
  obtain ⟨D,hD,hd⟩ := exists_aspect_wall_bound_of_inputs K C q T H hK hC hq₀ hq hT 7 (by decide)
  refine ⟨D,hD,?_⟩
  rintro L M ⟨ξ,hξ,herr⟩ hmode
  have bound := hd L (fun w h => stripWall .periodic K g M w h) ξ hξ
  have per : ∀ h, 3 ≤ h → h ≤ L → ∀ w, 1 ≤ w → w ≤ L → h ≤ 7 * w →
      stripWall .periodic K g M w h ≤ D := by
    refine bound ?_ ?_ ?_
    · intro h hh hH hhL
      obtain ⟨S,hq',hT'⟩ := hmode h hh hH hhL
      let p := fixedColumn h M true
      let r := fixedColumn h M false
      refine ⟨RodColumn h M, inferInstance, S.ratio, S.pinWeight p r, S.crossWeight p r,
        fun w => stripInteraction K g M w h,
        fun i => ⟨(S.ratio_mem i).1, (S.ratio_mem i).2.le, hq' i⟩, hT',
        S.abs_crossWeight_le p r, fun n hn => ⟨S.opposed_pos n hn,
          S.opposed_le_inv hK hg hh n hn⟩, ?_⟩
      rintro (_|w) hw hwL
      · omega
      have h₁ := (stripInteraction_bounds hK hg hh M (w+1)).2
      rw [S.stripWall_eq hh] at h₁
      exact ⟨S.log_aligned_le hK hg hh w, h₁, herr h hh hH hhL _ hw hwL, S.stripWall_eq hh w⟩
    · exact fun _ hh _ _ _ hj hjw _ => stripWall_antitone .periodic (fun _ => hh) hK hg M hj hjw
    · exact fun _ hh _ _ hw _ => stripWall_le hK g .periodic (fun _ => hh) M hw
  intro d w h hw hwL hh hhL ha
  have hb := per h hh hhL w hw hwL ha
  cases d
  · exact (stripWall_free_le_periodic hK hg hh M w).trans hb
  · exact hb

end TFIMCKG
