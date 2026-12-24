module

public import TFIMCKG.NewResults.Walls.Cover

/-!
# From bounded-aspect strips to the critical rod estimate

Appendix K.4.2. Factor the two neutral components on a cyclic axis
before taking the log ratio. The width of each component is at least
one seventh of the transverse height, including the smallest cuts.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L n h M : ℕ} {b d : Boundary} {K g C : ℝ}

namespace BlockAxis
open WallBand

variable (B : BlockAxis L b h d) (turn : Bool) (K g : ℝ) (M : ℕ)

theorem free_wallGridLog (A : BlockAxis L b n .free) (hn : 4 ≤ n)
    (hh : 2 ≤ h) (s : ℝ) :
    wallGridLog b K g M (A.overlap B turn) (blockRectangle turn (A.core false) B.full)
      (blockRectangle turn (A.core true) B.full) s =
    stripLogZ d K g M (n - 2 * (n/4)) h 1 s := by
  let R := middle hn
  have he (z : Site L → SlabTrace M) :
      (∑ i ∈ A.overlap B turn, wallSite K g (A.overlap B turn) (A.pins B turn s) z b i) =
        stripAction d K g 1 s (z ∘ R.chart A B turn) := by
    have h := R.sum_chart A B turn (spans_middle hn) hh K g s z
    rw [middle_cover] at h
    exact h
  unfold wallGridLog stripLogZ
  change logMeanExp (fun z : Site L → SlabTrace M => ∑ i ∈ A.overlap B turn,
    wallSite K g (A.overlap B turn) (A.pins B turn s) z b i) = _
  simp only [he]
  exact logMeanExp_restrict (R.chart A B turn) (stripAction d K g 1 s)

theorem periodic_wallGridLog (A : BlockAxis L b n .periodic) (hn : 4 ≤ n)
    (hh : 2 ≤ h) (s : ℝ) :
    wallGridLog b K g M (A.overlap B turn) (blockRectangle turn (A.core false) B.full)
      (blockRectangle turn (A.core true) B.full) s =
    stripLogZ d K g M (n/4) h 1 s + stripLogZ d K g M (n - 3 * (n/4)) h 1 s := by
  have he (z : Site L → SlabTrace M) :
      (∑ i ∈ A.overlap B turn, wallSite K g (A.overlap B turn) (A.pins B turn s) z b i) =
        stripAction d K g 1 s (z ∘ (near hn).chart A B turn) +
        stripAction d K g s 1 (z ∘ (far hn).chart A B turn) := by
    conv_lhs => arg 1; rw [← periodic_cover B turn hn A]
    rw [Finset.sum_union (periodic_disjoint B turn hn A),
      sum_chart _ A B turn (spans_near hn) hh, sum_chart _ A B turn (spans_far hn) hh]
    rfl
  rw [stripLogZ_swap d K g M (n - 3 * (n/4))]
  change logMeanExp (fun z : Site L → SlabTrace M => ∑ i ∈ A.overlap B turn,
    wallSite K g (A.overlap B turn) (A.pins B turn s) z b i) = _
  simp only [he]
  exact logMeanExp_disjoint _ _ (periodic_ne B turn hn A) (stripAction d K g 1 s)
    (stripAction d K g s 1)

theorem free_rodGridWall (A : BlockAxis L b n .free) (hn : 4 ≤ n)
    (hh : 2 ≤ h) :
    rodGridWall b K g M (blockRectangle turn A.full B.full)
      (blockRectangle turn (A.core false) B.full) (blockRectangle turn (A.core true) B.full) =
    stripWall d K g M (n - 2 * (n/4)) h := by
  rw [rodGridWall_eq_log,← overlap,free_wallGridLog B turn K g M A hn hh,
    free_wallGridLog B turn K g M A hn hh,stripWall]

theorem periodic_rodGridWall (A : BlockAxis L b n .periodic) (hn : 4 ≤ n)
    (hh : 2 ≤ h) :
    rodGridWall b K g M (blockRectangle turn A.full B.full)
      (blockRectangle turn (A.core false) B.full) (blockRectangle turn (A.core true) B.full) =
    stripWall d K g M (n/4) h + stripWall d K g M (n - 3 * (n/4)) h := by
  rw [rodGridWall_eq_log,← overlap,periodic_wallGridLog B turn K g M A hn hh,
    periodic_wallGridLog B turn K g M A hn hh,stripWall,stripWall]
  ring

end BlockAxis

/-- Only finitely many width and height pairs are needed for each square. -/
def StripWallBound (L : ℕ) (K g : ℝ) (M : ℕ) (C : ℝ) : Prop :=
  ∀ (d : Boundary) (w h : ℕ), 1 ≤ w → w ≤ L → 3 ≤ h → h ≤ L → h ≤ 7 * w →
    stripWall d K g M w h ≤ C

theorem StripWallBound.rectangle (hw : StripWallBound L K g M C) (hC : 0 ≤ C)
    (b : Boundary) : RodRectangleWalls L b K g M (2 * C) := by
  intro n h c d A B turn hn hh hle
  have hnL : n ≤ L := by simpa using Fintype.card_le_of_embedding A.toEmbedding
  have hhL := hle.trans hnL
  cases c
  · rw [BlockAxis.free_rodGridWall B turn K g M A hn (by omega)]
    exact (hw d _ h (by omega) (by omega) hh hhL (by omega)).trans (by linarith)
  · rw [BlockAxis.periodic_rodGridWall B turn K g M A hn (by omega),two_mul]
    exact add_le_add (hw d _ h (by omega) (by omega) hh hhL (by omega))
      (hw d _ h (by omega) (by omega) hh hhL (by omega))

open Filter in
theorem rod_polynomial_gap_of_strip_walls_of_inputs
    (hDSS : DisorderedStandardFiniteDSSSingleSite) (hK : 0 ≤ K) (hg : 0 < g)
    (hw : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ,
      ∃ᶠ t in atTop, StripWallBound L K g (rodGridIndex t) C) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg := by
  obtain ⟨C,hC,H⟩ := hw
  exact rod_polynomial_gap_of_rectangle_walls_of_inputs hDSS hK hg
    ⟨2*C,by positivity,fun L b _ => (H L).mono fun _ h => h.rectangle hC b⟩

end TFIMCKG
