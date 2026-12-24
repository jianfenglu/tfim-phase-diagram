module
public import TFIMCKG.OrderedAnnulusEmbeddedRate
public import TFIMCKG.OrderedPoissonGraphLimit

/-! Transfer the fixed subbox seam-connection supplier to all
sufficiently fine meshes. This supplies the same reference rate
for every block in a finite annular path chain. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

variable {E V : Type*} [Fintype E] [Fintype V] [Nonempty V]
variable [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]

theorem orderedHalfOpenCircleCell_zero (M : ℕ) : halfOpenCircleCell M 0 = 0 := by
  unfold halfOpenCircleCell fkTimeBin
  split <;> simp

def orderedAnnulusMeshSeamRate (s d : E → V) (J : E → ℝ) (g : ℝ) (x y : V) (M : ℕ) : ℝ :=
  orderedFKWeightedEvent (fkFreeBondMarginal (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g))
    (fun w => fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) w (x,0) (y,0))

def orderedAnnulusPlainSeamRate (s d : E → V) (J : E → ℝ) (g : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hg : 0 ≤ g) (x y : V) : ℝ :=
  commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg)
    (circleGraphMarkedClusters s d {0})
    (fun w => if circleGraphMarkedConnected s d {0} x y 0 0 (by simp) (by simp) w then 1 else 0)

theorem orderedAnnulusMeshSeamRate_tendsto (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g) (x y : V) :
    Tendsto (orderedAnnulusMeshSeamRate s d J g x y) atTop
      (𝓝 (orderedAnnulusPlainSeamRate s d J g hJ hg.le x y)) := by
  let Q : Finset ℝ := {0}
  let a : CircleGraphQuery V Q := (x,⟨0,by simp [Q]⟩)
  let b : CircleGraphQuery V Q := (y,⟨0,by simp [Q]⟩)
  let F (C : CircleGraphQuery V Q → CircleGraphQuery V Q → Bool) : ℝ := if C a b then 1 else 0
  have hF (C) : |F C| ≤ 1 := by unfold F; split <;> norm_num
  have hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1 := by
    intro q h
    simp only [Q,Finset.mem_singleton] at h
    subst q
    simp
  have h := graphMesh_fk_tendsto_physical_circle s d J hJ g hg Q hQ F hF
  have hLim : commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg.le)
      (circleGraphMarkedClusters s d Q) (fun w => F (markedCircleQueries s d Q w)) =
        orderedAnnulusPlainSeamRate s d J g hJ hg.le x y := by
    unfold orderedAnnulusPlainSeamRate
    congr 1
    funext w
    simp [F,a,b,Q,markedCircleQueries]
  rw [hLim] at h
  apply h.congr
  intro M
  unfold orderedAnnulusMeshSeamRate
  rw [orderedFKWeightedEvent_eq_average]
  congr 1
  funext w
  simp [F,a,b,Q,meshCircleQueries,orderedHalfOpenCircleCell_zero]

/-- Any strict fraction of the actual continuum reference rate
is valid for all sufficiently fine meshes. -/
theorem orderedAnnulusMeshSeamRate_eventually_lower (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g) (x y : V) (p : ℝ)
    (hp : p < orderedAnnulusPlainSeamRate s d J g hJ hg.le x y) :
    ∀ᶠ M in atTop, p ≤ orderedAnnulusMeshSeamRate s d J g x y M :=
  ((tendsto_order.mp (orderedAnnulusMeshSeamRate_tendsto s d J hJ g hg x y)).1 _ hp).mono
    (fun _ h => h.le)

end TFIMCKG
