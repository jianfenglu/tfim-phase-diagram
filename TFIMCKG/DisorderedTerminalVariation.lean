module
public import TFIMCKG.DisorderedStoppingActualSupportBill
public import TFIMCKG.DisorderedResamplingSupport
/-! Terminal observables are billed by their actual dependence set,
not the spread-out scheduled work list, with large-survival estimates
charged only when every late actual dependence set was large. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem disorderedTerminalVariation_actual {V X : Type*} [DecidableEq V]
    (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (baseline : V→X) (W : Finset V)
    (b n k : ℕ) (w : DisorderedGWForest b n k) (ε v c r : ℝ) (hv : 0≤v)
    (j : ℕ) (hj : (n+1)/2≤j) (hjn : j≤n)
    (S : ℕ→Finset V) (hCard : ∀ l,l≤n → (S l).card≤disorderedGWForestGeneration b n k l w)
    (f : (V→X)→ℝ) (hf : ∀ u, |f u|≤1) (hSup : disorderedSupported (S j) f)
    (hPast : ε*(n:ℝ)<((S j).card:ℝ) → ∀ l,(n+1)/2≤l → l≤n → ε*(n:ℝ)<((S l).card:ℝ))
    (hW : S j ⊆ W)
    (hConst : ∀ a : ℝ,Λ (fun _=>a)=0)
    (hVarSmall : ∀ T (F : (V→X)→ℝ),
      disorderedSupported T F → (∀ u,|F u|≤1) → ‖Λ F‖≤1+Real.exp (v*(T.card:ℝ)))
    (hVarLarge : ∀ F : (V→X)→ℝ,
      disorderedSupported W F → (∀ u,|F u|≤1) → ‖Λ F‖≤1+Real.exp (c*r)) :
    ‖Λ f‖ ≤
      (1+Real.exp (v*ε*(n:ℝ))) *
        (if 0<disorderedGWForestGeneration b n k (n/2) w then 1 else 0) +
      (1+Real.exp (c*r))*(if disorderedGWLargeLateEvent ε w then 1 else 0) := by
  have hP : 0≤(1+Real.exp (v*ε*(n:ℝ))) *
        (if 0<disorderedGWForestGeneration b n k (n/2) w then (1:ℝ) else 0) := by
    apply mul_nonneg (by positivity)
    split <;> norm_num
  have hQ : 0≤(1+Real.exp (c*r))*(if disorderedGWLargeLateEvent ε w then (1:ℝ) else 0) := by
    apply mul_nonneg (by positivity)
    split <;> norm_num
  by_cases hEmpty : S j=∅
  · have hEq : f=(fun _=>f baseline) := funext (fun u=>disorderedSupport_empty_const (hEmpty ▸ hSup) u baseline)
    rw [hEq,hConst,norm_zero]
    exact add_nonneg hP hQ
  · by_cases hsmall : ((S j).card:ℝ)≤ε*(n:ℝ)
    · have hn0 : 0<(S j).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
      have hLive : 0<disorderedGWForestGeneration b n k (n/2) w :=
        disorderedGWForestGeneration_survival_backwards b n k (n/2) j (by omega) w
          (hn0.trans_le (hCard j hjn))
      rw [if_pos hLive,mul_one]
      refine (hVarSmall _ f hSup hf).trans ?_
      apply le_trans _ (le_add_of_nonneg_right hQ)
      rw [mul_assoc v ε]
      exact add_le_add le_rfl (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsmall hv))
    · have hh : disorderedGWLargeLateEvent ε w := by
        intro l hl hn
        have hC := hCard l hn
        exact (hPast (lt_of_not_ge hsmall) l hl hn).trans_le (by exact_mod_cast hC)
      rw [if_pos hh,mul_one]
      exact (hVarLarge f (disorderedSupport_monotone hW hSup) hf).trans (le_add_of_nonneg_left hP)
end TFIMCKG
