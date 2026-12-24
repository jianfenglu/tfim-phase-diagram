module

public import TFIMCKG.NewResults.Wire.Law
public import TFIMCKG.NewResults.Wire.Plateau
public import TFIMCKG.NewResults.Wire.Centers

/-!
# Two nearby observations of the number of escaping components

Appendix J.9.3, L5387 and L5391–5396. Compare a small window at
a displaced center and a larger one at the origin. A common
subevent uses the small inner disk and a much larger outer disk
at the displaced center. All three probabilities are taken at the
same mesh.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Wire
open Glue
open scoped Classical

variable {w n M k r a b c d : ℕ} {K g ε : ℝ}
  {z y : CylinderVertex w n} {U : CylinderShape w n M}

theorem event.weaken (h : event z k a b U) (hac : a ≤ c) (hdb : d ≤ b) :
    event z k c d U := Several.mono h (window_mono M z hac) (window_mono M z hdb)

theorem event_mono (hK : 0 < K) (hg : 0 < g) (M : ℕ) (z : CylinderVertex w n)
    (k : ℕ) (hac : a ≤ c) (hdb : d ≤ b) :
    law (M := M) K g (event z k a b) ≤ law (M := M) K g (event z k c d) :=
  law_mono hK hg fun _ h => h.weaken hac hdb

/-- A common deterministic bound on the four radii. -/
theorem scales (hK : 0 < K) (hg : 0 < g) (hε : 0 < ε) (k r : ℕ) (f : ℕ → ℕ) :
    ∃ N : ℕ, ∀ {w n : ℕ} (M : ℕ) (z : CylinderVertex w n), ∃ a b c d : ℕ,
      r ≤ a ∧ f a ≤ b ∧ f b ≤ c ∧ f c ≤ d ∧ d ≤ N ∧
      law (M := M) K g (event z k a b) ≤ law (M := M) K g (event z k a (f d)) + ε ∧
      law (M := M) K g (event z k c d) ≤ law (M := M) K g (event z k a (f d)) + ε := by
  obtain ⟨N,hN⟩ := finite_plateau hε r f
  refine ⟨N,fun M z => hN (fun i j => law (M := M) K g (event z k i j))
    (fun _ _ => donorMass_nonneg _ _ (nonneg hK hg) _) (fun _ _ => law_le_one hK hg _)
    (fun _ _ _ hi => event_mono hK hg M z k hi le_rfl)
    (fun _ _ _ hj => event_mono hK hg M z k le_rfl hj)⟩

variable [NeZero w] [NeZero n]

theorem window_shift {u : ℕ} (hy : y ∈ centeredBox z u) (h : u+a ≤ c) :
    window M y a ⊆ window M z c :=
  Set.preimage_mono ((centeredBox_subset_add_of_mem hy).trans (centeredBox_mono z h))

theorem window_shift_back {u : ℕ} (hy : y ∈ centeredBox z u) (h : u+1+d ≤ b) :
    window M z d ⊆ window M y b := window_shift (mem_centeredBox_symm hy) h

theorem event_shift {u : ℕ} (hy : y ∈ centeredBox z u) (hi : u+a ≤ c) (ho : u+1+d ≤ b)
    (h : event y k a b U) : event z k c d U :=
  Several.mono h (window_shift hy hi) (window_shift_back hy ho)

theorem compare_large (hK : 0 < K) (hg : 0 < g) {u T : ℕ}
    (hy : y ∈ centeredBox z u) (hi : u+a ≤ c) (ho : u+1+d ≤ T) (hb : b ≤ T)
    (hp : law (M := M) K g (event z k c d) ≤ law (M := M) K g (event z k a T) + ε) :
    law (M := M) K g (fun U => event z k c d U ∧ ¬ event y k a b U) ≤ ε := by
  refine (law_diff hK hg (C := event y k a T) (fun _ => event_shift hy hi ho)
    (fun _ h => h.weaken le_rfl hb)).trans ?_
  rw [law_event_eq K g M z y k a T,sub_le_iff_le_add']
  exact hp

theorem compare_small (hK : 0 < K) (hg : 0 < g) {u T : ℕ}
    (hy : y ∈ centeredBox z u) (hi : u+a ≤ c) (ho : u+1+d ≤ T) (hb : b ≤ T)
    (hp : law (M := M) K g (event z k a b) ≤ law (M := M) K g (event z k a T) + ε) :
    law (M := M) K g (fun U => event y k a b U ∧ ¬ event z k c d U) ≤ ε := by
  refine (law_diff hK hg (C := event y k a T) (fun _ h => h.weaken le_rfl hb)
    (fun _ => event_shift hy hi ho)).trans ?_
  rw [law_event_eq K g M z y k a T,law_event_eq K g M z y k a b,sub_le_iff_le_add']
  exact hp

end TFIMCKG.Wire
