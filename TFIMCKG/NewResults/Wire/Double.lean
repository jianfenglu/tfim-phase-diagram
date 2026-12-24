module

public import TFIMCKG.NewResults.Wire.Stable
public import TFIMCKG.NewResults.Wire.Merge

/-!
# Two escaping components at a fixed inner radius

Appendix J.9.3, p. 140, L5387. The observation in a disjoint window
is unchanged by wiring the small disk. A similar observation in the
large window is destroyed unless a third component was present.
The cost depends only on the original disk.
-/

public section
namespace TFIMCKG.Wire
open scoped Classical

variable {w n M r a b c d t : ℕ} [NeZero w] [NeZero n] {K g ε : ℝ}

/-- Charge a two-component observation either to a third component,
a discrepancy of the windows, or an output discrepancy. -/
theorem charge_two (hK : 0 < K) (hg : 0 < g) (hw : 2 ≤ w) (hn : 2 ≤ n) (hM : 1 ≤ M)
    (z y : CylinderVertex w n) (hr : r ≤ c) (ht : d ≤ t) (hab : a ≤ b) (hcd : c ≤ d)
    (hdis : Disjoint (centeredBox y b) (centeredBox z r))
    (h₁ : law (M := M) K g (fun U => event z 2 c d U ∧ ¬ event y 2 a b U) ≤ ε)
    (h₂ : law (M := M) K g (fun U => event y 2 a b U ∧ ¬ event z 2 c d U) ≤ ε)
    (h₃ : law (M := M) K g (event z 3 c d) ≤ ε) :
    law (M := M) K g (event z 2 r t) ≤ ε / toll K g r + ε + ε := by
  let A (U : CylinderShape w n M) := event z 2 r t U ∧ event y 2 a b U ∧ ¬ event z 3 c d U
  have hw' : toll K g r * law K g A ≤ ε := by
    refine le_trans (wire_disk hK hg hw hn hM z r (A := A)
      (B := fun U => event y 2 a b U ∧ ¬ event z 2 c d U) ?_) h₂
    rintro U W ⟨he,ho,ht'⟩ ha hs _
    have hh : Disjoint (window M y b) (window M z r) :=
      Set.disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp hdis h h'
    exact ⟨Several.off ho (window_mono M y hab) ha hh,
      merge ha hs (window_mono M z hr) (window_mono M z hcd) (he.weaken le_rfl ht) ht'⟩
  have hx := (le_div_iff₀' (toll_pos hK g r)).mpr hw'
  let B (U : CylinderShape w n M) := event z 2 r t U ∧ ¬ event z 3 c d U
  have hb : law K g B ≤ ε / toll K g r + ε := by
    refine le_trans (law_union hK hg ?_) (add_le_add hx h₁)
    intro U hu
    by_cases h : event y 2 a b U
    · exact Or.inl ⟨hu.1,h,hu.2⟩
    exact Or.inr ⟨hu.1.weaken hr ht,h⟩
  refine le_trans (law_union hK hg ?_) (add_le_add hb h₃)
  intro U hu
  exact (Classical.em (event z 3 c d U)).elim Or.inr fun h => Or.inl ⟨hu,h⟩

/-- Bounds on two discrepancies from one pair of close probabilities. -/
theorem disjoint_test (hK : 0 < K) (hg : 0 < g) (hw : 4*b+6 ≤ w)
    (hn : 2 ≤ n) (hM : 1 ≤ M) (z : CylinderVertex w n)
    (hra : r ≤ a) (hab : a ≤ b) (hbc : 8*b+20 ≤ c) (hcd : c ≤ d) (ht : d ≤ t)
    {T : ℕ} (hT : 8*d+20 ≤ T)
    (hp : law (M := M) K g (event z 2 a b) ≤ law (M := M) K g (event z 2 a T) + ε)
    (hq : law (M := M) K g (event z 2 c d) ≤ law (M := M) K g (event z 2 a T) + ε)
    (h₃ : law (M := M) K g (event z 3 c d) ≤ ε) :
    law (M := M) K g (event z 2 r t) ≤ ε / toll K g r + ε + ε := by
  obtain ⟨y,hy,hdis⟩ := exists_disjoint_centeredBox z b hw
  refine charge_two hK hg (by omega) hn hM z y (by omega) ht hab hcd
    (hdis.symm.mono (centeredBox_mono y (by omega)) (centeredBox_mono z (by omega)))
    (compare_large hK hg hy (by omega) (by omega) (by omega) hq)
    (compare_small hK hg hy (by omega) (by omega) (by omega) hp) h₃

end TFIMCKG.Wire
