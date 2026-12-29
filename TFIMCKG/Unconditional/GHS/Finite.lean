module

public import TFIMCKG.Unconditional.GHS.Polynomial
public import TFIMCKG.Unconditional.GHS.Third

/-!
# Finite ferromagnetic Ising GHS

In the four-replica coordinates every edge contributes a nonnegative
linear combination of matching row products. Each field contributes
only the sum row. The third cumulant is therefore nonpositive by the
four-replica identity and positivity of the tilted monomial sum.
-/

@[expose] public noncomputable section
namespace TFIMCKG
namespace GHS

private def assemble (V : Type) : ((SpinConfig V × SpinConfig V) ×
    (SpinConfig V × SpinConfig V)) ≃ (V → Quad) :=
  let e := (Equiv.arrowProdEquivProdArrow V (fun _ => Bool) (fun _ => Bool)).symm
  (e.prodCongr e).trans
    (Equiv.arrowProdEquivProdArrow V (fun _ => Bool × Bool) (fun _ => Bool × Bool)).symm

variable {V E : Type} [Fintype V] [Fintype E]
    (src dst : E → V) (J : E → ℝ) (h : V → ℝ)

private def energy (s : V → Quad) : ℝ :=
  (∑ e, J e / 4 * (A (s (src e)) * A (s (dst e)) + B (s (src e)) * B (s (dst e)) +
    C (s (src e)) * C (s (dst e)) + D (s (src e)) * D (s (dst e)))) +
  ∑ x, h x * A (s x)

private theorem energy_poly (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x) :
    PositivePoly (energy src dst J h) := by
  unfold energy
  refine .add (PositivePoly.sum fun e => ?_) (PositivePoly.sum fun x => ?_)
  · refine .scale (div_nonneg (hJ e) (by norm_num)) ?_
    exact .add (.add (.add
      ((PositivePoly.siteA _).mul (.siteA _))
      ((PositivePoly.siteB _).mul (.siteB _)))
      ((PositivePoly.siteC _).mul (.siteC _)))
      ((PositivePoly.siteD _).mul (.siteD _))
  · exact .scale (hh x) (.siteA x)

private theorem regroup (a b c d u v w r : ℝ) :
    (a + u + (b + v)) + (c + w + (d + r)) =
    (a + b + (c + d)) + (u + v + (w + r)) := by ring

private theorem four_weight (p : (SpinConfig V × SpinConfig V) ×
    (SpinConfig V × SpinConfig V)) :
    pairLaw (pairLaw (disorderedIsingWeight src dst J h)) p =
      Real.exp (energy src dst J h (assemble V p)) := by
  simp only [pairLaw, disorderedIsingWeight, fkSpinWeight, ← Real.exp_sum, ← Real.exp_add]
  apply congrArg Real.exp
  rw [regroup]
  simp only [energy, ← Finset.sum_add_distrib]
  have hass (x : V) : assemble V p x = ((p.1.1 x, p.1.2 x), (p.2.1 x, p.2.2 x)) := rfl
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [A,B,C,D,hass]
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [A,hass]
    ring

variable [DecidableEq V]

private theorem four_normalized (W : SpinConfig V → ℝ)
    (p : (SpinConfig V × SpinConfig V) × (SpinConfig V × SpinConfig V)) :
    pairLaw (pairLaw (disorderedSpinNormalized W)) p =
      pairLaw (pairLaw W) p / (∑ t, W t) ^ 4 := by
  simp only [disorderedSpinNormalized, pairLaw, div_eq_mul_inv, ← inv_pow]
  ring

private theorem tilted_mean_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ x, 0 ≤ h x)
    (f : (V → Quad) → ℝ) (hf : PositivePoly f) :
    let q := disorderedSpinNormalized (disorderedIsingWeight src dst J h)
    0 ≤ disorderedLawMean (pairLaw (pairLaw q)) (fun p => f (assemble V p)) := by
  let W := disorderedIsingWeight src dst J h
  intro q
  have hsum := (energy_poly src dst J h hJ hh).exp_mul_sum_nonneg hf
  rw [← (assemble V).sum_comp] at hsum
  have hdiv := div_nonneg hsum (by positivity : 0 ≤ (∑ t, W t) ^ 4)
  rw [Finset.sum_div] at hdiv
  refine hdiv.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
  simp only [q, four_normalized, W, four_weight, div_mul_eq_mul_div]

end GHS
open GHS

/-- The third truncated spin correlation is nonpositive in each finite
ferromagnetic Ising law with nonnegative site fields, including repeated
observation sites, parallel edges and loops. -/
theorem finiteIsingGHS : OrderedFiniteFerromagneticIsingGHS := by
  intro V E _ _ _ src dst J h hJ hh x y z
  have hq := disorderedSpinNormalized_law _ (disorderedIsingWeight_pos src dst J h)
  let S (x : V) (σ : SpinConfig V) := spin (σ x)
  have hid := third_replica_identity hq.2 (S x) (S y) (S z)
  have hp := tilted_mean_nonneg src dst J h hJ hh
    (fun s => B (s x) * C (s y) * D (s z))
    (((PositivePoly.siteB x).mul (.siteC y)).mul (.siteD z))
  exact nonpos_of_mul_nonneg_right (hp.trans_eq hid) (by norm_num)

end TFIMCKG
