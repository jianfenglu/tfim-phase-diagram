module
public import TFIMCKG.CriticalShellRates

/-! The four actual boundary faces and the finite-size shell rate. The corner
appears once for each of its two distinct outward bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

abbrev CriticalSquareExit (r : ℕ) := Fin 4 × Fin (2*r+1)

def criticalExitInner (r : ℕ) (e : CriticalSquareExit r) : Site (2*r+1) :=
  if e.1.val = 0 then (0,e.2)
  else if e.1.val = 1 then (Fin.last (2*r),e.2)
  else if e.1.val = 2 then (e.2,0)
  else (e.2,Fin.last (2*r))

theorem criticalExitInner_on_boundary (r : ℕ) (e : CriticalSquareExit r) :
    criticalBoxBoundary r (criticalExitInner r e) := by
  unfold criticalExitInner
  split_ifs <;> simp [criticalBoxBoundary]

theorem criticalFace_budget (r : ℕ) : (Fintype.card (CriticalSquareExit r) : ℝ) ≤ 8*((r:ℝ)+1) := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  linarith

/-- Take the explicit finite square exit sums to the curve and obtain
the exact static inverse-radius shell supplier. -/
theorem criticalFreeShell_of_ordered_exit_sums (K g : ℝ)
    (hK : 0 < K) (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 K))
    (h : ∀ r : ℕ, 2 ≤ r → ∀ᶠ j : ℕ in atTop,
      1 ≤ k j * Real.exp (2*g) *
        ∑ e : CriticalSquareExit r,
          criticalBornCorrelation (2*r+1) .free (k j) g (criticalBoxCenter r) (criticalExitInner r e)) :
    ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      (1 / (8*K*Real.exp (2*g))) / ((r:ℝ)+1) ≤
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y := by
  intro r hr
  obtain ⟨e,he⟩ := criticalPeriodic_pair_at_limit (2*r+1) .free k K g
    (8*((r:ℝ)+1)) hK (by positivity) (criticalFace_budget r)
    (criticalBoxCenter r) (criticalExitInner r) hk (h r hr)
  refine ⟨criticalExitInner r e,criticalExitInner_on_boundary r e,?_⟩
  convert he using 1
  rw [div_div]
  congr 1
  ring
end TFIMCKG
