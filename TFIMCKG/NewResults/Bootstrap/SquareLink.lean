module

public import TFIMCKG.NewResults.Bootstrap.Link
public import TFIMCKG.NewResults.Bootstrap.Rotate
public import TFIMCKG.NewResults.Winding.Weight
public import TFIMCKG.CriticalSimonTorusEmbedding

/-!
# An equal-time critical link on the periodic square

Appendix I.4.1, p. 112, L4643–4647. Embed the genuine free square with its
time circles in the periodic mesh. Increasing the remaining couplings
preserves the lower bound for the pair. Orient its endpoints along the
first axis for the transfer estimate.
-/

public section
namespace TFIMCKG

open Filter

/-- The free box is an induced subgraph. Restore the ambient bonds by
ferromagnetic monotonicity and use the forward edge list for the torus. -/
theorem free_mesh_link_le_cylinder {r L M : ℕ} {K g : ℝ}
    (h : 2*r+3 ≤ L) (hK : 0 ≤ K) (hg : 0 < g) (x y : FKTrotterVertex (2*r+1) M) :
    fkConnectionProb (fkTrotterSrc (b := .free)) fkTrotterDst (fkTrotterCoupling K g) x y ≤
      disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (cylinderCoupling K K K) g)
        (simonTorusInnerVertex h M x) (simonTorusInnerVertex h M y) := by
  rw [cylinderTwoPoint_eq (by omega : 3 ≤ L), ← simonTorusInner_connection h M K g x y,
    ← disorderedZeroTwoPoint_eq_FK]
  apply disorderedIsingZeroTwoPoint_mono
  · intro e
    unfold simonInsideWeight
    split_ifs <;> first | exact fkTrotterCoupling_nonneg hK hg e | exact le_rfl
  · intro e
    unfold simonInsideWeight
    split_ifs <;> first | exact fkTrotterCoupling_nonneg hK hg e | exact le_rfl

/-- For any sufficiently large ambient square choose the oriented pair
before the mesh, with the same constant for all radii and side lengths. -/
theorem critical_square_mesh_link_of_side (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∀ L : ℕ, 2*r+3 ≤ L →
      ∃ x y : CylinderVertex L L, x.1.val + r = y.1.val ∧
        ∀ᶠ M : ℕ in atTop, c ≤ (r : ℝ) *
          disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
            (graphFKCoupling M (cylinderCoupling K K K) g) (x, 0) (y, 0) := by
  intro K
  have hK : 0 < K := tfim_thermalCriticalCoupling_pos hg.le
  obtain ⟨c, hc, h⟩ := critical_free_mesh_link g hg
  refine ⟨c, hc, fun r hr L hL => ?_⟩
  obtain ⟨y, hy, hm⟩ := h r hr
  let a := criticalTorusInner hL (criticalBoxCenter r)
  let b := criticalTorusInner hL y
  have hor : a.1.val + r = b.1.val ∨ b.1.val + r = a.1.val ∨
      a.2.val + r = b.2.val ∨ b.2.val + r = a.2.val := by
    let offset := r + 1 - r
    change offset + r + r = offset + y.1.val ∨ offset + y.1.val + r = offset + r ∨
      offset + r + r = offset + y.2.val ∨ offset + y.2.val + r = offset + r
    unfold criticalBoxBoundary at hy
    omega
  obtain ⟨x, z, hxz, he⟩ := exists_cylinderTwoPoint_oriented a b hor
  refine ⟨x, z, hxz, ?_⟩
  filter_upwards [hm] with M hM
  rw [← he M K g]
  exact hM.trans (mul_le_mul_of_nonneg_left
    (free_mesh_link_le_cylinder (M := M) hL hK.le hg (criticalBoxCenter r, 0) (y, 0))
    (Nat.cast_nonneg r))

/-- The critical link at horizontal separation `r` on a square of side `4r`. -/
theorem critical_square_mesh_link (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∀ᶠ M : ℕ in atTop,
      ∃ x y : CylinderVertex (4*r) (4*r), x.1.val + r = y.1.val ∧
        c ≤ (r : ℝ) *
          disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
            (graphFKCoupling M (cylinderCoupling K K K) g) (x, (0 : Fin (M+1))) (y, 0) := by
  intro K
  obtain ⟨c, hc, h⟩ := critical_square_mesh_link_of_side g hg
  refine ⟨c, hc, fun r hr => ?_⟩
  obtain ⟨x, y, hxy, hm⟩ := h r hr (4*r) (by omega)
  exact hm.mono fun _ hM => ⟨x, y, hxy, hM⟩

end TFIMCKG
