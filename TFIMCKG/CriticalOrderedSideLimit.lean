module
public import TFIMCKG.CriticalBoundaryTelescope
public import TFIMCKG.CriticalMeshTime

/-! A route to the critical shell signal through strictly positive
ordered-side magnetization. It keeps the physical finite-boundary estimate
and the thermodynamic order input separate, and never exchanges limits. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators

/-- First take the mesh limit at each fixed outer volume; only then let the
outer volume tend to infinity. The positive limiting magnetization cancels. -/
theorem criticalExit_of_positive_ordered_side {E : Type*} [Fintype E]
    (K C p : ℝ) (hp : 0 < p)
    (cM : ℕ → E → ℝ) (c : E → ℝ)
    (mM : ℕ → ℕ → Option E → ℝ) (m : ℕ → Option E → ℝ)
    (hc : ∀ e, Tendsto (fun j => cM j e) atTop (𝓝 (c e)))
    (hm : ∀ N i, Tendsto (fun j => mM N j i) atTop (𝓝 (m N i)))
    (hthermo : ∀ i, Tendsto (fun N => m N i) atTop (𝓝 p))
    (hf : ∀ᶠ N : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      mM N j none ≤ (((j : ℝ)+1) * Real.tanh (K / ((j : ℝ)+1))) *
        C * ∑ e, cM j e * mM N j (some e)) :
    1 ≤ K * C * ∑ e, c e := by
  have h1 : ∀ᶠ N : ℕ in atTop, m N none ≤ K*C*∑ e, c e*m N (some e) := by
    filter_upwards [hf] with N hN
    have hsum : Tendsto (fun j : ℕ => ∑ e, cM j e * mM N j (some e))
        atTop (𝓝 (∑ e, c e * m N (some e))) :=
      tendsto_finsetSum _ fun e _ => (hc e).mul (hm N (some e))
    have hlim := ((criticalMesh_tanh_strength_tendsto K).mul_const C).mul hsum
    exact le_of_tendsto_of_tendsto (hm N none) hlim hN
  have hsum : Tendsto (fun N : ℕ => ∑ e, c e * m N (some e)) atTop
      (𝓝 (∑ e, c e * p)) :=
    tendsto_finsetSum _ fun e _ => (hthermo (some e)).const_mul (c e)
  have hlim := le_of_tendsto_of_tendsto (hthermo none) (hsum.const_mul (K*C)) h1
  rw [← Finset.sum_mul, ← mul_assoc] at hlim
  exact (le_of_mul_le_mul_right (by simpa only [one_mul] using hlim : 1*p ≤ _) hp)

/-- One-sided continuity from any strictly ordered sequence transfers
the lower shell sum to the limiting critical coupling. -/
theorem criticalExit_at_limit_of_ordered_side {E : Type*} [Fintype E]
    (K : ℕ → ℝ) (Kc C : ℝ) (c : ℕ → E → ℝ) (cc : E → ℝ)
    (hK : Tendsto K atTop (𝓝 Kc))
    (hc : ∀ e, Tendsto (fun j => c j e) atTop (𝓝 (cc e)))
    (h : ∀ᶠ j : ℕ in atTop, 1 ≤ K j * C * ∑ e, c j e) :
    1 ≤ Kc * C * ∑ e, cc e := by
  have ht : Tendsto (fun j => ∑ e, c j e) atTop (𝓝 (∑ e, cc e)) :=
    tendsto_finsetSum _ fun e _ => hc e
  exact ge_of_tendsto ((hK.mul_const C).mul ht) h

end TFIMCKG
