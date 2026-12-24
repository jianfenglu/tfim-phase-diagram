module
public import TFIMCKG.OrderedIntermediatePhysicalEquilibrium
public import TFIMCKG.OrderedFKOpenBoxChart
public import TFIMCKG.CriticalSquareEmbedding
public import Mathlib.Topology.Order.MonotoneConvergence

/-! The growing centered axial Born sequence is monotone from the
literal open square embedding. Its limit does not require a presumed
thermodynamic pair formula, an FKG lower floor, or a convergence rate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology BigOperators

def orderedAxialFiniteBorn (v g : ℝ) (r N : ℕ) : ℝ :=
  criticalBornCorrelation (2*(r+N)+1) .free v g (criticalBoxCenter (r+N))
    (orderedCenteredAxialTarget (r+N) r (Nat.le_add_right r N))

theorem orderedAxialFiniteBorn_mono (v g : ℝ) (hv : 0≤v) (hg : 0<g) (r : ℕ) :
    Monotone (orderedAxialFiniteBorn v g r) := by
  intro n N hn
  let A := r+n
  let B := r+N
  have hAB : A≤B := Nat.add_le_add_left hn r
  have hfit : B-A+(2*A+1)≤2*B+1 := by omega
  let ev := orderedOpenBoxSite (B-A) (B-A) hfit hfit
  let ee := orderedOpenBoxBond (B-A) (B-A) hfit hfit
  let x := criticalBoxCenter A
  let y := orderedCenteredAxialTarget A r (Nat.le_add_right r n)
  have hx : ev x=criticalBoxCenter B := by
    apply Prod.ext <;> apply Fin.ext
    all_goals
      change B-A+A=B
      omega
  have hy : ev y=orderedCenteredAxialTarget B r (Nat.le_add_right r N) := by
    apply Prod.ext <;> apply Fin.ext
    · change B-A+(A+r)=B+r
      omega
    · change B-A+A=B
      omega
  have h := criticalBornCorrelation_le_of_bandGraph (embeddingComplementEquiv ev)
    (embeddingComplementEquiv ee)
    (fun e => orderedOpenBoxBond_incidence (B-A) (B-A) hfit hfit e) v g hv hg x y
  change criticalBornCorrelation _ .free _ _ x y ≤ criticalBornCorrelation _ .free _ _ (ev x) (ev y) at h
  rw [hx,hy] at h
  exact h

theorem orderedAxialFiniteBorn_le_one (v g : ℝ) (r N : ℕ) :
    orderedAxialFiniteBorn v g r N≤1 := by
  let L := 2*(r+N)+1
  let x := criticalBoxCenter (r+N)
  let y := orderedCenteredAxialTarget (r+N) r (Nat.le_add_right r N)
  let w := orderedGibbsMass (hamiltonian L .free v g) (hamiltonian_isHermitian L .free v g)
  change (∑ z : SpinConfig (Site L),spin (z x)*spin (z y)*w z)≤1
  calc
    _ ≤ ∑ z,w z := by
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_of_le_one_left (orderedGibbsMass_nonneg (hamiltonian_isHermitian L .free v g) z)
      cases hx : z x <;> cases hy : z y <;> norm_num [spin,hx,hy]
    _ = 1 := orderedGibbsMass_sum _

def orderedAxialBornLimit (v g : ℝ) (r : ℕ) : ℝ :=
  ⨆ N : ℕ, orderedAxialFiniteBorn v g r N

theorem orderedAxialFiniteBorn_tendsto (v g : ℝ) (hv : 0≤v) (hg : 0<g) (r : ℕ) :
    Tendsto (orderedAxialFiniteBorn v g r) atTop (𝓝 (orderedAxialBornLimit v g r)) := by
  apply tendsto_atTop_ciSup (orderedAxialFiniteBorn_mono v g hv hg r)
  exact ⟨1,by rintro _ ⟨N,rfl⟩; exact orderedAxialFiniteBorn_le_one v g r N⟩

end TFIMCKG
