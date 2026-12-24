module
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Finite-window squeeze for a joint connection test in the actual free law.
The increasing open-ordered test in each fixed window must separately be
proved to have the registered limiting probability. This module does not
assume the existence of a simultaneous probability coupling of volumes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

theorem orderedFK_window_squeeze {a b : ℕ → ℝ} {c : ℕ → ℕ → ℝ} {p : ℝ}
    (hb : Tendsto b atTop (𝓝 p))
    (hc : ∀ w, Tendsto (c w) atTop (𝓝 (b w)))
    (hul : ∀ᶠ n in atTop, a n ≤ b n)
    (hlw : ∀ w, ∀ᶠ n in atTop, c w n ≤ a n) :
    Tendsto a atTop (𝓝 p) := by
  rw [tendsto_order]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw⟩ := ((tendsto_order.mp hb).1 x hx).exists
    filter_upwards [(tendsto_order.mp (hc w)).1 x hw, hlw w] with n hn hm
    exact hn.trans_le hm
  · intro x hx
    filter_upwards [(tendsto_order.mp hb).2 x hx, hul] with n hn hm
    exact hm.trans_lt hn

theorem orderedFK_window_Tendsto_from_same_test_bounds
    {a b d : ℕ → ℝ} {c e : ℕ → ℕ → ℝ} {p : ℝ}
    (hb : Tendsto b atTop (𝓝 p)) (hd : Tendsto d atTop (𝓝 p))
    (hc : ∀ w, Tendsto (c w) atTop (𝓝 (b w)))
    (he : ∀ w, Tendsto (e w) atTop (𝓝 (d w)))
    (hlw : ∀ w, ∀ᶠ n in atTop, c w n ≤ a n)
    (huw : ∀ w, ∀ᶠ n in atTop, a n ≤ e w n) :
    Tendsto a atTop (𝓝 p) := by
  rw [tendsto_order]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw⟩ := ((tendsto_order.mp hb).1 x hx).exists
    filter_upwards [(tendsto_order.mp (hc w)).1 x hw, hlw w] with n hn hm
    exact hn.trans_le hm
  · intro x hx
    obtain ⟨w, hw⟩ := ((tendsto_order.mp hd).2 x hx).exists
    filter_upwards [(tendsto_order.mp (he w)).2 x hw, huw w] with n hn hm
    exact hm.trans_lt hn

/-- Upgrade cylinder convergence to a fixed-window test via a uniform
absolute error estimate on both the physical and limiting measures. -/
theorem orderedFK_uniform_cylinder_approximation
    {a err b : ℕ → ℝ} {grid : ℕ → ℕ → ℝ} {p : ℝ}
    (herr : Tendsto err atTop (𝓝 0))
    (hgrid : ∀ j, Tendsto (grid j) atTop (𝓝 (b j)))
    (hfinite : ∀ j, ∀ᶠ n in atTop, |a n - grid j n| ≤ err j)
    (hlimit : ∀ j, |b j - p| ≤ err j) :
    Tendsto a atTop (𝓝 p) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨j, hj⟩ := ((tendsto_order.mp herr).2 (ε/3) (by linarith)).exists
  have hgrid' := (Metric.tendsto_atTop.1 (hgrid j)) (ε/3) (by linarith)
  obtain ⟨m, hm⟩ := hgrid'
  obtain ⟨l, hl⟩ := eventually_atTop.mp (hfinite j)
  refine ⟨max m l, fun n hn => ?_⟩
  have h1 := hl n ((le_max_right m l).trans hn)
  have h2 := hm n ((le_max_left m l).trans hn)
  rw [Real.dist_eq] at h2 ⊢
  have hr : |a n-p| ≤ |a n-grid j n|+|grid j n-b j|+|b j-p| := by
    calc
      |a n-p| = |((a n-grid j n)+(grid j n-b j))+(b j-p)| := by
        congr 1
        ring
      _ ≤ |(a n-grid j n)+(grid j n-b j)|+|b j-p|  := abs_add_le ((a n-grid j n)+(grid j n-b j)) (b j-p)
      _ ≤ _  := add_le_add (abs_add_le (a n-grid j n) (grid j n-b j)) le_rfl
  linarith [hlimit j]

end TFIMCKG
