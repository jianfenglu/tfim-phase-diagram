module
public import TFIMCKG.FiniteFKCorrelation
public import TFIMCKG.CriticalTemporalColumn
public import TFIMCKG.OrderedTrotterLimit

/-! Passing the literal finite two-point FK connectivity at time zero to
the true quantum Born correlation. No change of variables or Gibbs law. -/

@[expose] public noncomputable section

namespace TFIMCKG
open Filter
open scoped Topology BigOperators Classical Matrix

/-- FKG connectivity of the actual two measured seam spins converges to
their Born two-point function on the fixed physical volume. -/
theorem fkTrotterSameTimeConnection_tendsto (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (x y : Site L) :
    Tendsto (fun M : ℕ =>
      fkFreeAverage (fkTrotterSrc (M := M) (b := b)) fkTrotterDst
        (fkTrotterCoupling K g)
        (fun a => if fkIntrinsicConnected fkTrotterSrc fkTrotterDst a (x,0) (y,0) then 1 else 0))
      atTop (𝓝 (∑ s : SpinConfig (Site L), (spin (s x) * spin (s y) : ℝ) *
        orderedGibbsMass (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) s)) := by
  let F (s : SpinConfig (Site L)) := (spin (s x) * spin (s y) : ℝ)
  have h := fkTrotterSeamExpectation_tendsto L b K g hg F
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro M
  let src := fkTrotterSrc (L := L) (M := M) (b := b)
  let dst := fkTrotterDst (L := L) (M := M) (b := b)
  let J : FKTrotterEdge L M b → ℝ := fkTrotterCoupling K g
  have h₁ := (fkSpinExpectation_eq_joint src dst J
    (fun s : FKTrotterVertex L M → Bool => F (fkTrotterSeam s))).symm
  change fkJointSpinAverage src dst J
      (fun s : FKTrotterVertex L M → Bool => F (fkTrotterSeam s)) =
    fkFreeAverage src dst J (fun a => if fkIntrinsicConnected src dst a (x,0) (y,0) then 1 else 0)
  exact h₁.trans (fkFreeSpin_twoPoint_eq_connection src dst J (x,0) (y,0))

/-- A uniform-on-fine-mesh time-zero connectivity bound passes to the
physical Born law with its precise constant. -/
theorem quantumBorn_twoPoint_ge_of_fkTrotterSameTime (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (x y : Site L) (a : ℝ)
    (hm : ∀ᶠ M : ℕ in atTop, a ≤
      fkFreeAverage (fkTrotterSrc (M := M) (b := b)) fkTrotterDst
        (fkTrotterCoupling K g)
        (fun w => if fkIntrinsicConnected fkTrotterSrc fkTrotterDst w (x,0) (y,0) then 1 else 0)) :
    a ≤ ∑ s : SpinConfig (Site L), (spin (s x) * spin (s y) : ℝ) *
      orderedGibbsMass (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) s :=
  ge_of_tendsto (fkTrotterSameTimeConnection_tendsto L b K g hg x y) hm


/-- A bounded-below actual space-time signal on sufficiently fine meshes
passes to equal time in the true quantum Gibbs law, with the explicit
mesh-uniform factor exp(-2g). The tested time can vary with mesh size. -/
theorem quantumBorn_twoPoint_ge_of_fkTrotterSpaceTime (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) (a : ℝ) (ha : 0 ≤ a)
    (hm : ∀ᶠ M : ℕ in atTop, ∃ s : Fin (M+1), a ≤
      fkFreeAverage (fkTrotterSrc (M := M) (b := b)) fkTrotterDst
        (fkTrotterCoupling K g)
        (fun w => if fkIntrinsicConnected fkTrotterSrc fkTrotterDst w (x,0) (y,s) then 1 else 0)) :
    a * Real.exp (-2*g) ≤ ∑ s : SpinConfig (Site L), (spin (s x) * spin (s y) : ℝ) *
      orderedGibbsMass (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) s := by
  apply quantumBorn_twoPoint_ge_of_fkTrotterSameTime L b K g hg x y
  filter_upwards [hm] with M h
  obtain ⟨s, hs⟩ := h
  exact fkTrotter_signal_to_sameTime (M := M) b K g hK hg x y s ha hs

end TFIMCKG
