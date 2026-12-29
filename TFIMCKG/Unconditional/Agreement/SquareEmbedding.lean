module
public import TFIMCKG.Unconditional.Agreement.MeshEmbedding
public import TFIMCKG.Unconditional.Agreement.DensityLimit

/-! Translate a smaller square into a larger one. Pinning all sites outside
its strict interior includes the large square's boundary and permits exact
restriction to the smaller square. -/
@[expose] public noncomputable section
namespace TFIMCKG.Agreement
open scoped Classical BigOperators

variable {r R dx dy : ℕ}

private def displacedPins (h : OrderedDisplacedSquareFit r R dx dy) :
    Set (Site (2*R+1)) :=
  {y | ∀ x, orderedFKCenteredSiteEmbedding h x = y → criticalBoxBoundary r x}

private theorem displacedPins_image (h : OrderedDisplacedSquareFit r R dx dy)
    (x : Site (2*r+1)) :
    orderedFKCenteredSiteEmbedding h x ∈ displacedPins h ↔ criticalBoxBoundary r x := by
  refine ⟨fun hx => hx x rfl, ?_⟩
  intro hx y hy
  rwa [(orderedFKCenteredSiteEmbedding h).injective hy]

private theorem displacedPins_outer (h : OrderedDisplacedSquareFit r R dx dy)
    (y : OrderedRectOuter (orderedDisplacedDLRCore r R dx dy)) :
    orderedDisplacedDLRVertexEquiv h (.inr y) ∈ displacedPins h := by
  intro x hx
  have he : Sum.inl x = Sum.inr y := (orderedDisplacedDLRVertexEquiv h).injective hx
  cases he

private theorem displacedPins_subset (h : OrderedDisplacedSquareFit r R dx dy) :
    {y | criticalBoxBoundary R y} ⊆ displacedPins h := by
  intro y hy x hxy
  subst y
  change dx+x.1.val = 0 ∨ dx+x.1.val = 2*R ∨ dy+x.2.val = 0 ∨ dy+x.2.val = 2*R at hy
  have h₁ := x.1.isLt
  have h₂ := x.2.isLt
  have h₃ := h.left
  have h₄ := h.right
  have h₅ := h.bottom
  have h₆ := h.top
  omega

private theorem displacedPins_drop (h : OrderedDisplacedSquareFit r R dx dy)
    (e : OrderedRectBond (2*R) (2*R)) (he : ¬ ∃ i, orderedFKCenteredBondEmbedding h i = e) :
    orderedRectBondSrc e ∈ displacedPins h ∧ orderedRectBondDst e ∈ displacedPins h := by
  obtain ⟨(i|j)|k,rfl⟩ := (orderedDisplacedDLREdgeEquiv h).surjective e
  · exact False.elim (he ⟨i,rfl⟩)
  · rcases orderedDisplacedDLR_incidence h (.inl (.inr j)) with ⟨hs,hd⟩|⟨hs,hd⟩
    · rw [← hs, ← hd]
      exact ⟨displacedPins_outer h _, displacedPins_outer h _⟩
    · rw [← hd, ← hs]
      exact ⟨displacedPins_outer h _, displacedPins_outer h _⟩
  · have hpin := (displacedPins_image h _).mpr (criticalExitInner_on_boundary r k)
    rcases orderedDisplacedDLR_incidence h (.inr k) with ⟨hs,hd⟩|⟨hs,hd⟩
    · rw [← hs, ← hd]
      exact ⟨hpin,displacedPins_outer h _⟩
    · rw [← hd, ← hs]
      exact ⟨displacedPins_outer h _,hpin⟩

/-- Excess number of bridges on one spatial bond over the full time circle. -/
def bridgeGap (R M : ℕ) (K g : ℝ) (e : OrderedRectBond (2*R) (2*R)) : ℝ :=
  ∑ t : Fin (M+1),
    (meshEdge M orderedRectBondSrc orderedRectBondDst {x | criticalBoxBoundary R x}
        K g (.inl (e,t)) -
      meshEdge M orderedRectBondSrc orderedRectBondDst ∅ K g (.inl (e,t)))

theorem bridgeGap_nonneg (R M : ℕ) {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g)
    (e : OrderedRectBond (2*R) (2*R)) : 0 ≤ bridgeGap R M K g e :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (meshEdge_le _ _ _ _ hK hg _)

theorem bridgeGap_embed (h : OrderedDisplacedSquareFit r R dx dy) (M : ℕ)
    {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (e : OrderedRectBond (2*r) (2*r)) :
    bridgeGap R M K g (orderedFKCenteredBondEmbedding h e) ≤ bridgeGap r M K g e := by
  apply Finset.sum_le_sum
  intro t _
  exact meshEdge_sub_embed M (orderedFKCenteredSiteEmbedding h)
    (orderedFKCenteredBondEmbedding h) _ _ _ _ _ _ (displacedPins h)
    (orderedFKCenteredEmbedding_incidence h) (displacedPins_image h)
    (fun _ hy x hx => False.elim (hy ⟨x,hx⟩)) (displacedPins_drop h)
    (displacedPins_subset h) ⟨(0,0), Or.inl rfl⟩ hK hg e t

theorem densityGap_eq_sum (R M : ℕ) (K g : ℝ) :
    densityGap K g (R,M) = (∑ e, bridgeGap R M K g e) / ((R:ℝ)+1)^2 := by
  simp only [densityGap, density, meshBridgeMean_eq_sum, bridgeGap, Finset.sum_sub_distrib,
    sub_div]

end TFIMCKG.Agreement
