module
public import TFIMCKG.CriticalSimonTorusFaces
/-! Discharge the finite Simon–Lieb premise on the actual periodic TFIM
mesh, then apply the pinned manuscript's susceptibility-divergence route. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology Matrix ComplexOrder

theorem criticalPointwiseSimonLieb_for_torus {r L : ℕ} (h : 2*r+3 ≤ L)
    (n : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    criticalPointwiseSimonLieb n K g (criticalTorusInside h)
      (criticalTorusInner h (criticalBoxCenter r)) (criticalTorusFace h) := by
  intro y hy t
  let a := simonTorusInnerVertex h n
  let A : Set (FKTrotterVertex L n) := Set.range a
  let s := fkTrotterSrc (L:=L) (M:=n) (b:=.periodic)
  let d := fkTrotterDst (L:=L) (M:=n) (b:=.periodic)
  let J := fkTrotterCoupling (L:=L) (M:=n) (b:=.periodic) K g
  let x := a (criticalBoxCenter r,0)
  have hx : x ∈ A := ⟨_,rfl⟩
  have hya : (y,t) ∉ A := fun p => hy ((simonTorusInnerVertex_mem h n _).mp p)
  have H := simonLieb_finite s d A hx hya J (fkTrotterCoupling_nonneg hK hg)
  refine H.trans_eq ?_
  symm
  let e := Equiv.ofBijective (simonTorusFaceEdgeCrossing h n) (simonTorusFaceEdgeCrossing_bijective h n)
  refine Fintype.sum_equiv e _ _ (fun p => ?_)
  have hi := (simonTorusFaceEdge_ends h n p).1
  have ho := (simonTorusFaceEdge_ends h n p).2
  change _ = Real.tanh (J (simonTorusFaceEdge h n p)) *
    fkConnectionProb s d (simonInsideWeight s d A J) x
      (simonInner s d A (simonTorusFaceEdge h n p)) *
    fkConnectionProb s d J (simonOuter s d A (simonTorusFaceEdge h n p)) (y,t)
  rw [hi,ho]
  rw [simonTorusInner_connection h n K g (criticalBoxCenter r,0) (criticalExitInner r p.1,p.2)]
  have hJ : J (simonTorusFaceEdge h n p) = K / ((n:ℝ)+1) := by
    change K / ((n+1:ℕ):ℝ) = _
    rw [Nat.cast_add,Nat.cast_one]
  rw [hJ]
  rfl

theorem criticalFreeShell_of_periodic_susceptibility_divergence (K g : ℝ)
    (hK : 0 < K) (hg : 0 < g)
    (hdiv : Tendsto (fun L : ℕ =>
      criticalTimeSusceptibility (L+1) .periodic K g (0,0)) atTop atTop) :
    ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      (1 / (8*K*Real.exp (2*g))) / ((r:ℝ)+1) ≤
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y :=
  criticalFreeShell_of_actual_torus_inputs K g hK hg hdiv
    (fun _ _ h n => criticalPointwiseSimonLieb_for_torus h n K g hK.le hg)

theorem tfim_critical_three_rates_of_periodic_susceptibility_divergence (K g : ℝ)
    (hK : 0 < K) (hg : 0 < g)
    (hdiv : Tendsto (fun L : ℕ =>
      criticalTimeSusceptibility (L+1) .periodic K g (0,0)) atTop atTop) :
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℕ) (b : Boundary), 8 ≤ L →
      let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
      let η := A * Real.log ((L:ℝ)+2)^6 / (L:ℝ)^2
      tfimGaussianKMSGap L b K g ≤ η ∧
      (∀ α : ℝ, (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α * umegakiEntropy ρ σ ≤ gaussianEntropyProduction (hamiltonian_isHermitian L b K g)
          (pauliProposals L) ρ) → α ≤ 2 * η) ∧
      (∀ t : ℝ, 0 ≤ t → (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        ρ.PosSemidef → ρ.trace = 1 → matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ-σ.matrix)/2 ≤ 1/4) →
        Real.log 2 / η ≤ t) := by
  apply tfim_critical_three_rates_of_free_shell K g (1 / (8*K*Real.exp (2*g))) hK.le hg
  · positivity
  · exact criticalFreeShell_of_periodic_susceptibility_divergence K g hK hg hdiv

end TFIMCKG
