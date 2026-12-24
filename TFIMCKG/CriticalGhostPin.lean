module
public import TFIMCKG.CriticalGhostRotation

/-! A permanent ghost in the symmetric finite Ising graph equals
the plus-conditioned spin mean; the phase is not chosen by an
unnormalized assumption. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V E : Type*} [Fintype V] [Fintype E]

private def flipSpins (V : Type*) : (V → Bool) ≃ (V → Bool) where
  toFun := fun s x => !s x
  invFun := fun s x => !s x
  left_inv s := funext fun x => by simp
  right_inv s := funext fun x => by simp

omit [Fintype V] in
private theorem flipSpins_weight (src dst : E → V) (J : E → ℝ) (s : V → Bool) :
    fkSpinWeight src dst J (flipSpins V s) = fkSpinWeight src dst J s := by
  unfold fkSpinWeight
  apply Finset.prod_congr rfl
  intro e _
  change Real.exp (J e * spin (!s (src e)) * spin (!s (dst e))) =
    Real.exp (J e * spin (s (src e)) * spin (s (dst e)))
  simp

/-- Exact ghost connectivity and the spin conditioned on its plus color. -/
theorem fk_ghostConnection_eq_plusMean (src dst : E → V) (J : E → ℝ) (u v : V) :
    fkFreeAverage src dst J (fun a => if fkIntrinsicConnected src dst a u v then 1 else 0) =
      (∑ s : V → Bool, if s u then spin (s v) * fkSpinWeight src dst J s else 0) /
      (∑ s : V → Bool, if s u then fkSpinWeight src dst J s else 0) := by
  let W := fkSpinWeight src dst J
  let N (s : V → Bool) := if s u then spin (s v) * W s else (0:ℝ)
  let D (s : V → Bool) := if s u then W s else (0:ℝ)
  let φ := flipSpins V
  have hN (s : V → Bool) :
      (spin (s u) * spin (s v)) * W s = N s + N (φ s) := by
    have hp : W (φ s) = W s := flipSpins_weight src dst J s
    dsimp only [N]
    rw [hp]
    change _ = _ + (if !s u then spin (!s v) * W s else 0)
    cases hu : s u <;> cases hv : s v <;> simp_all [spin]
  have hD (s : V → Bool) : W s = D s + D (φ s) := by
    have hp : W (φ s) = W s := flipSpins_weight src dst J s
    dsimp only [D]
    rw [hp]
    change _ = _ + (if !s u then W s else 0)
    cases hu : s u <;> simp_all
  have hnum : (∑ s : V → Bool, (spin (s u) * spin (s v)) * W s) = (2:ℝ) * ∑ s, N s := by
    simp_rw [hN, Finset.sum_add_distrib, φ.sum_comp N, two_mul]
  have hden : (∑ s : V → Bool, W s) = (2:ℝ) * ∑ s, D s := by
    calc
      _ = ∑ s, (D s + D (φ s)) := Finset.sum_congr rfl fun s _ => hD s
      _ = _ := by rw [Finset.sum_add_distrib, φ.sum_comp D, two_mul]
  rw [← fkFreeSpin_twoPoint_eq_connection src dst J u v]
  have hn := hnum
  have hd := hden
  change (∑ s : V → Bool, (spin (s u) * spin (s v)) * W s) / (∑ s, W s) =
    (∑ s, N s) / (∑ s, D s)
  rw [hn, hd, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end TFIMCKG
