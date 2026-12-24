module
public import TFIMCKG.CriticalGhostTelescope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Exact free zero-field single-spin tilt used with the finite
Ding–Song–Sun one-bond response comparison. -/
@[expose] public noncomputable section

namespace TFIMCKG
open scoped BigOperators Classical

private theorem spin_not_eq_neg (x : Bool) : spin (!x) = -spin x := by
  cases x <;> norm_num [spin]

private theorem free_exp_tilt_eq (u : ℝ) (q : Bool) :
    Real.exp (u*spin q) = Real.cosh u + Real.sinh u * spin q := by
  cases q <;> simp [spin, Real.cosh_eq, Real.sinh_eq] <;> ring

/-- Expand a single-site field around an exactly flip-symmetric law. -/
theorem critical_singleSite_tilt_formula {S : Type*} [Fintype S]
    (φ : S ≃ S) (w : S → ℝ) (f g : S → Bool) (u : ℝ)
    (hw : ∀ s, w (φ s) = w s)
    (hf : ∀ s, f (φ s) = !f s)
    (hg : ∀ s, g (φ s) = !g s) :
    (∑ s, w s * Real.exp (u*spin (g s)) * spin (f s)) /
      (∑ s, w s * Real.exp (u*spin (g s))) =
    Real.tanh u * ((∑ s, w s * (spin (f s)*spin (g s))) / ∑ s, w s) := by
  have hz (a : S → Bool) (ha : ∀ s, a (φ s) = !a s) : (∑ s, w s * spin (a s)) = 0 := by
    have h := φ.sum_comp (fun s => w s * spin (a s))
    simp only [hw, ha, spin_not_eq_neg, mul_neg, Finset.sum_neg_distrib] at h
    linarith
  have hden :
      (∑ s, w s * Real.exp (u*spin (g s))) = Real.cosh u * ∑ s, w s := by
    simp_rw [free_exp_tilt_eq]
    calc
      _ = ∑ s, (Real.cosh u*w s + Real.sinh u*(w s*spin (g s))) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz _ hg, mul_zero, add_zero]
  have hnum :
      (∑ s, w s * Real.exp (u*spin (g s)) * spin (f s)) =
       Real.sinh u * ∑ s, w s * (spin (f s)*spin (g s)) := by
    simp_rw [free_exp_tilt_eq]
    calc
      _ = ∑ s, (Real.cosh u*(w s*spin (f s)) + Real.sinh u*(w s*(spin (f s)*spin (g s)))) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz _ hf, mul_zero, zero_add]
  rw [hnum, hden, Real.tanh_eq_sinh_div_cosh, div_mul_div_comm]

/-- The same tilt identity in the actual finite Ising graph, with its
zero-field two-point replaced by the exact free FK connection probability. -/
theorem fk_singleSite_tilt_formula {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (J : E → ℝ) (o x : V) (u : ℝ) :
    (∑ s : V → Bool, fkSpinWeight src dst J s * Real.exp (u*spin (s x)) * spin (s o)) /
      (∑ s : V → Bool, fkSpinWeight src dst J s * Real.exp (u*spin (s x))) =
    Real.tanh u * fkFreeAverage src dst J (fun a =>
      if fkIntrinsicConnected src dst a o x then 1 else 0) := by
  classical
  let flip : (V → Bool) → (V → Bool) := fun s v => !s v
  have hflip : Function.Involutive flip := by intro s; funext v; simp [flip]
  let φ : (V → Bool) ≃ (V → Bool) := ⟨flip, flip, hflip, hflip⟩
  have hw (s : V → Bool) : fkSpinWeight src dst J (φ s) = fkSpinWeight src dst J s := by
    unfold fkSpinWeight
    apply Finset.prod_congr rfl
    intro e _
    change Real.exp (J e * spin (!s (src e)) * spin (!s (dst e))) =
      Real.exp (J e * spin (s (src e)) * spin (s (dst e)))
    simp
  rw [critical_singleSite_tilt_formula φ (fkSpinWeight src dst J) (fun s => s o) (fun s => s x)
    u hw (fun _ => rfl) (fun _ => rfl)]
  congr 1
  rw [← fkFreeSpin_twoPoint_eq_connection]
  congr 1
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

end TFIMCKG
