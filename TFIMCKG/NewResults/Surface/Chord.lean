module

public import TFIMCKG.NewResults.Surface.Distribution
public import TFIMCKG.NewResults.Surface.Secants

/-!
# A chord bound for the free-height cylinder

Appendix J.4.3, p. 128, L5109–5114. Apply the discrete chord estimate
to the finite log partition function at fixed circumference. The same
slope controls the deficits at every sampled height.
-/

public section
namespace TFIMCKG

/-- At heights `(j+1)*d`, all chord deficits are bounded by the central
second difference, uniformly over `0 ≤ j ≤ 2*m`. -/
theorem cylinderLogZ_free_chord {K : ℝ} (hK : 0 ≤ K) (g : ℝ) (M L : ℕ)
    {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    let Z (j : ℕ) := cylinderLogZ K g K 0 M L ((j+1)*d)
    ∃ β : ℝ, ∀ j : ℕ, j ≤ 2*m →
      Z 0 + j * β - Z j ∈ Set.Icc 0 (Z 0 + Z (2*m) - 2 * Z m) := by
  intro Z
  refine ⟨(Z (2*m) - Z 0) / ((2*m : ℕ) : ℝ), chord_deficit_mem_Icc (Z := Z) ?_ hm⟩
  exact midpoint_convex_progression (α := cylinderLogZ K g K 0 M L)
    (cylinderLogZ_free_midpoint hK g M L) hd

end TFIMCKG
