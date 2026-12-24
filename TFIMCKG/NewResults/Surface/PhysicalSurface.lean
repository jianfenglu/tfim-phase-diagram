module

public import TFIMCKG.NewResults.Surface.PhysicalBulk
public import TFIMCKG.NewResults.Surface.PhysicalSeam
import TFIMCKG.NewResults.Surface.Secants
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The free surface correction

Appendix J.4.1, p. 127, L5094–5097. The periodic growth rate in the
rotated orientation bounds the cost of additional free rows. In the
infinite-circumference limit this gives monotonicity after subtracting
the bulk pressure. The seam bound then gives a finite surface limit.
-/

public section
namespace TFIMCKG
open Filter Topology

variable {K g : ℝ}

/-- The physical bulk and surface limits, including the linear seam
comparison with the periodic rate and the secant estimate (J.18). -/
theorem thermalCylinderLogZ_free_surface (hK : 0 ≤ K) (hg : 0 < g) :
    ∃ (p q : ℕ → ℝ) (P t C : ℝ),
      (∀ h : ℕ, Tendsto (fun W : ℕ => thermalCylinderLogZ K g K 0 W h / W)
        atTop (𝓝 (p h))) ∧
      (∀ h : ℕ, Tendsto (fun W : ℕ => thermalCylinderLogZ K g K K W h / W)
        atTop (𝓝 (q h))) ∧
      Tendsto (fun n : ℕ => thermalCylinderLogZ K g K K n n / (n : ℝ)^2) atTop (𝓝 P) ∧
      0 < C ∧ (∀ n : ℕ, 1 ≤ n →
        thermalCylinderLogZ K g K K n n - (n : ℝ)^2 * P ∈ Set.Icc 0 C) ∧
      let α (h : ℕ) := p h - h * P
      let f (h : ℕ) := q h - h * P
      (∀ h : ℕ, 1 ≤ h → f h ∈ Set.Icc 0 (C / h) ∧ α h ∈ Set.Icc (f h - K) (f h)) ∧
      AntitoneOn α (Set.Ici 1) ∧ Tendsto α atTop (𝓝 t) ∧ t ∈ Set.Icc (-K) 0 ∧
      ∀ d j : ℕ, 1 ≤ d → 1 ≤ j →
        α d - α (j*d) ∈ Set.Icc 0 (((j : ℝ) - 1) * (α d - α (2*d))) := by
  obtain ⟨p, hp, _, _⟩ := thermalCylinderLogZ_div_limit hK hg 0
  obtain ⟨q, P, C, hq, hsq, hr, _, hC, hu⟩ := thermalCylinderLogZ_periodic_bulk hK hg
  let α (h : ℕ) := p h - h * P
  let f (h : ℕ) := q h - h * P
  have hb (h : ℕ) (hh : 1 ≤ h) : α h ∈ Set.Icc (f h - K) (f h) := by
    obtain ⟨hl, hr'⟩ := thermalCylinderLogZ_limit_seam_sub_mem hK hg hh (hp h) (hq h)
    dsimp only [α, f]
    exact ⟨by linarith only [hr'], by linarith only [hl]⟩
  have hanti : AntitoneOn α (Set.Ici 1) := by
    intro m hm n _ hmn
    refine le_of_tendsto_of_tendsto' ((hp n).sub (hr.const_mul (n : ℝ)))
      ((hp m).sub (hr.const_mul (m : ℝ))) fun W => ?_
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg W)
    linarith only [thermalCylinderLogZ_free_step hK hg (hq W) hm hmn]
  have hmid : ∀ {a b c : ℕ}, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + c = b + b →
      2 * α b ≤ α a + α c := by
    intro a b c ha hb hc habc
    have he : (a : ℝ) + c = b + (b : ℝ) := by exact_mod_cast habc
    dsimp only [α]
    linarith only [thermalCylinderLogZ_free_limit_midpoint hK hg (fun h _ => hp h)
      ha hb hc habc, congrArg (· * P) he]
  have hl (h : ℕ) (hh : 1 ≤ h) : -K ≤ α h := by
    refine le_trans ?_ (hb h hh).1
    simpa only [zero_sub] using sub_le_sub (show 0 ≤ f h from (hu h hh).1.1) (le_refl K)
  have hbd : BddBelow (α '' Set.Ici 1) := by
    refine ⟨-K, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    exact hl h hh
  have ht := Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici hanti hbd
  have hz : Tendsto (fun h : ℕ => C / h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨p, q, P, _, C, hp, hq, hsq, hC, fun n hn => (hu n hn).2,
    fun h hh => ⟨(hu h hh).1, hb h hh⟩, hanti, ht, ⟨?_, ?_⟩,
    fun _ _ => secant_mem_Icc_of_midpoint_convex hanti hmid⟩
  · exact ge_of_tendsto ht ((eventually_ge_atTop 1).mono hl)
  · refine le_of_tendsto_of_tendsto ht hz ?_
    filter_upwards [eventually_ge_atTop 1] with h hh
    exact (hb h hh).2.trans (hu h hh).1.2

end TFIMCKG
