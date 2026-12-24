module
public import TFIMCKG.CriticalOneSpinTilt

/-! Literal finite Ising signed-field response used by the alternative
critical boundary telescope. Ding–Song–Sun is explicit at its original
finite-graph scope and is not asserted as a new kernel theorem here. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Finite spin mean under arbitrary longitudinal fields. -/
def fkSpinFieldMean (src dst : E → V) (J : E → ℝ) (a : V → ℝ) (o : V) : ℝ :=
  let W := fun s : V → Bool => fkSpinWeight src dst J s *
    Real.exp (∑ x : V, a x * spin (s x))
  (∑ s, W s * spin (s o)) / ∑ s, W s

def fkSingleSiteField (x : V) (u : ℝ) : V → ℝ := fun y => if y = x then u else 0

theorem fkSpinFieldMean_singleSite (src dst : E → V) (J : E → ℝ)
    (o x : V) (u : ℝ) :
    fkSpinFieldMean src dst J (fkSingleSiteField x u) o =
      Real.tanh u * fkFreeAverage src dst J (fun a =>
        if fkIntrinsicConnected src dst a o x then 1 else 0) := by
  unfold fkSpinFieldMean
  have hsum (s : V → Bool) : (∑ y : V, fkSingleSiteField x u y * spin (s y)) =
      u * spin (s x) := by simp [fkSingleSiteField, ite_mul]
  simp_rw [hsum]
  exact fk_singleSite_tilt_formula src dst J o x u

/-- Convert the external finite signed-field comparison, at a single
perturbed site, to the exact bond-toggle price in the telescope. -/
theorem fkDSS_singleBond_toggle (src dst : E → V) (J : E → ℝ)
    (o x : V) (u : ℝ) (h : V → ℝ)
    (hDSS : fkSpinFieldMean src dst J (h + fkSingleSiteField x u) o -
        fkSpinFieldMean src dst J (h - fkSingleSiteField x u) o ≤
      fkSpinFieldMean src dst J (fkSingleSiteField x u) o -
        fkSpinFieldMean src dst J (fkSingleSiteField x (-u)) o) :
    fkSpinFieldMean src dst J (h + fkSingleSiteField x u) o -
        fkSpinFieldMean src dst J (h - fkSingleSiteField x u) o ≤
      2 * Real.tanh u * fkFreeAverage src dst J (fun a =>
        if fkIntrinsicConnected src dst a o x then 1 else 0) := by
  refine hDSS.trans_eq ?_
  simp only [fkSpinFieldMean_singleSite, Real.tanh_neg]
  ring

/-- A finite inner field created by actual crossing bonds from the
specified exterior spin assignment to the inner vertices. -/
def fkFieldOfBoundaryBonds {I : Type*} [Fintype I]
    (x : I → V) (j : I → ℝ) (t : I → Bool) : V → ℝ :=
  ∑ e : I, fkSingleSiteField (x e) (j e * spin (t e))

/-- Changing one exterior spin can affect several crossing bonds.
Telescope through the individual physical bonds, not through the
collapsed total field at that site. -/
theorem fkDSS_boundary_bond_telescope {I U : Type*} [Fintype I]
    (src dst : E → V) (J : E → ℝ) (o : V)
    (xi : I → V) (xo : I → U) (j : I → ℝ)
    (hDSS : ∀ (x : V) (u : ℝ) (h : V → ℝ), 0 ≤ u →
      fkSpinFieldMean src dst J (h + fkSingleSiteField x u) o -
        fkSpinFieldMean src dst J (h - fkSingleSiteField x u) o ≤
      fkSpinFieldMean src dst J (fkSingleSiteField x u) o -
        fkSpinFieldMean src dst J (fkSingleSiteField x (-u)) o)
    (hj : ∀ e, 0 ≤ j e) (a b : U → Bool) (hab : a ≤ b) :
    fkSpinFieldMean src dst J (fkFieldOfBoundaryBonds xi j (b ∘ xo)) o -
        fkSpinFieldMean src dst J (fkFieldOfBoundaryBonds xi j (a ∘ xo)) o ≤
      ∑ e : I, if a (xo e) = b (xo e) then 0 else
        (2 * Real.tanh (j e) * fkFreeAverage src dst J (fun ω =>
          if fkIntrinsicConnected src dst ω o (xi e) then 1 else 0)) := by
  let F (t : I → Bool) := fkSpinFieldMean src dst J (fkFieldOfBoundaryBonds xi j t) o
  let c (e : I) := 2 * Real.tanh (j e) * fkFreeAverage src dst J (fun ω =>
    if fkIntrinsicConnected src dst ω o (xi e) then 1 else 0)
  apply criticalBoundary_telescope F c _ (a ∘ xo) (b ∘ xo) (fun e => hab (xo e))
  intro e a' b' he₀ he₁ heq
  let h := ∑ i ∈ (Finset.univ : Finset I).erase e,
    fkSingleSiteField (xi i) (j i * spin (a' i))
  have hl : fkFieldOfBoundaryBonds xi j a' = h - fkSingleSiteField (xi e) (j e) := by
    unfold fkFieldOfBoundaryBonds
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    ext v
    simp [h, fkSingleSiteField, he₀, spin]
    split <;> ring
  have hs :
      (∑ i ∈ (Finset.univ : Finset I).erase e, fkSingleSiteField (xi i) (j i*spin (b' i))) = h :=
    Finset.sum_congr rfl fun i hi => by rw [← heq i (Finset.mem_erase.mp hi).1]
  have hr : fkFieldOfBoundaryBonds xi j b' = h + fkSingleSiteField (xi e) (j e) := by
    unfold fkFieldOfBoundaryBonds
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), hs]
    simp [he₁, spin, add_comm]
  dsimp [F,c]
  rw [hl,hr]
  exact fkDSS_singleBond_toggle src dst J o (xi e) (j e) h
    (hDSS (xi e) (j e) h (hj e))

/-- Actual finite ghost comparison after telescoping all the crossing
bonds. This is the finite shell inequality before using the conditional
spin disintegration and the periodic time-column estimate. -/
theorem fkDSS_ghost_boundary {I O G : Type*} [Fintype I] [Fintype O] [Fintype G]
    (src dst : E → V) (J : E → ℝ) (o : V)
    (s d : G → O) (A : G → ℝ) (hA : ∀ e, 0 ≤ A e) (u₀ : O)
    (xi : I → V) (xo : I → O) (j : I → ℝ)
    (hDSS : ∀ (x : V) (u : ℝ) (h : V → ℝ), 0 ≤ u →
      fkSpinFieldMean src dst J (h + fkSingleSiteField x u) o -
        fkSpinFieldMean src dst J (h - fkSingleSiteField x u) o ≤
      fkSpinFieldMean src dst J (fkSingleSiteField x u) o -
        fkSpinFieldMean src dst J (fkSingleSiteField x (-u)) o)
    (hj : ∀ e, 0 ≤ j e) :
    2 * fkJointSpinAverage s d A (fun a => spin (a u₀) *
        fkSpinFieldMean src dst J (fkFieldOfBoundaryBonds xi j (a ∘ xo)) o) ≤
      ∑ i : I, (2 * Real.tanh (j i) * fkFreeAverage src dst J (fun ω =>
          if fkIntrinsicConnected src dst ω o (xi i) then 1 else 0)) *
        fkFreeAverage s d A (fun ω =>
          if fkIntrinsicConnected s d ω u₀ (xo i) then 1 else 0) := by
  refine criticalGhost_spin_telescope s d A hA u₀ xo
    (fun a => fkSpinFieldMean src dst J (fkFieldOfBoundaryBonds xi j a) o)
    (fun i => 2 * Real.tanh (j i) * fkFreeAverage src dst J (fun ω =>
      if fkIntrinsicConnected src dst ω o (xi i) then 1 else 0)) ?_
  intro i a b ha hb he
  have hab : a ≤ b := by
    intro k
    by_cases hk : k = i
    · subst k
      rw [ha,hb]
      exact (by decide : (false : Bool) ≤ true)
    · exact le_of_eq (he k hk)
  have h := fkDSS_boundary_bond_telescope src dst J o xi id j hDSS hj a b hab
  have hs : (∑ e : I, if a e = b e then 0 else
        (2 * Real.tanh (j e) * fkFreeAverage src dst J (fun ω =>
          if fkIntrinsicConnected src dst ω o (xi e) then 1 else 0))) =
      2 * Real.tanh (j i) * fkFreeAverage src dst J (fun ω =>
          if fkIntrinsicConnected src dst ω o (xi i) then 1 else 0) := by
    rw [Finset.sum_eq_single i]
    · simp [ha,hb]
    · intro k _ hk
      simp [he k hk]
    · simp
  simpa only [Function.comp_id, id_eq, hs] using h

end TFIMCKG
