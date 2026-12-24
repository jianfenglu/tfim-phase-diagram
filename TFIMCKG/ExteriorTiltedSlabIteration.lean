module
public import TFIMCKG.ExteriorTiltedStepGronwall

/-! Finite planar collar stepping without taking a supremum over an
unbounded parameter. A final tilt pulls back to a specific admissible
earlier tilt at every endpoint. This is the induction following (6.7). -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set

theorem exterior_tilted_slab_iterate {E : ℕ→Type*}
    (a : ∀k,E k→ℝ) (n : ℕ) (h K ε : ℝ)
    (hh : 0≤h) (hK : 0≤K) (hε : 0≤ε)
    (h0 : ∀x,a 0 x≤0)
    (hStep : ∀k<n,∀x : E (k+1),∃ y : E k,
      a (k+1) x≤(a k y+h*ε)*Real.exp (h*K)) :
    ∀k≤n,∀x : E k, a k x≤((k:ℝ)*h)*ε*Real.exp (((k:ℝ)*h)*K) := by
  have hbound (k : ℕ) : k≤n→∀x : E k, a k x≤((k:ℝ)*h)*ε*Real.exp (((k:ℝ)*h)*K) := by
    induction k with
    | zero =>
      intro _ x
      simpa using h0 x
    | succ k ih =>
      intro hk x
      obtain ⟨y,hx⟩ := hStep k (by omega) x
      have hy := ih (by omega) y
      let t : ℝ := (k:ℝ)*h
      have ht : 0≤t := by unfold t; positivity
      have he : 1≤Real.exp (t*K) := Real.one_le_exp (mul_nonneg ht hK)
      have hs : ((k+1:ℕ):ℝ)*h=t+h := by push_cast; unfold t; ring
      rw [hs]
      calc
        _ ≤ (a k y+h*ε)*Real.exp (h*K) := hx
        _ ≤ (t*ε*Real.exp (t*K)+h*ε*Real.exp (t*K))*Real.exp (h*K) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact add_le_add hy (le_mul_of_one_le_right (mul_nonneg hh hε) he)
        _ = _ := by
          rw [←add_mul,mul_assoc,←Real.exp_add]
          congr 1 <;> ring
  exact hbound

/-- The actual two-dimensional ledger: total time τ=n*h, hence the
volume collar count R times h times (1+L)^3 is polylogarithmic if
h≤C*(1+L)/R. This is a conditional composition lemma, not an operator
bound or an LPPL consequence. -/
theorem exterior_tilted_planar_collar_budget
    (R L C τ h e : ℝ) (hR : 0<R) (hL : 0≤L) (hC : 0≤C)
    (ht : 0≤τ) (hh : 0≤h) (he : 0≤e)
    (hStep : h≤C*(1+L)/R) (hScreen : R^2*e≤1) :
    τ*(R^2*e+R*h*(1+L)^3)≤τ*(1+C*(1+L)^4) := by
  have A := (le_div_iff₀ hR).mp hStep
  have B := mul_le_mul_of_nonneg_right A (show 0≤(1+L)^3 by positivity)
  apply mul_le_mul_of_nonneg_left (add_le_add hScreen ?_) ht
  convert B using 1 <;> ring

end TFIMCKG
