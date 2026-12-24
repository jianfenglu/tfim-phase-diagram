module
public import TFIMCKG.OrderedPeriodicNeighborConcrete

/-! Nonconflicting physical comparison regions are disjoint.
This uses genuine two-sided seam margins; there is no clipping of
the comparison box near the first measured block. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedPeriodicInsetCoord_distance {L : ℕ} (R : ℕ) (x y : Fin L)
    (hxL : R≤x.val) (hxR : x.val+R<L)
    (h : disorderedCoordinateDistance .periodic x y≤R) : Nat.dist x.val y.val≤R := by
  have hy := y.isLt
  unfold disorderedCoordinateDistance Nat.dist at h
  unfold Nat.dist
  simp only [min_def] at h
  split_ifs at h <;> omega

theorem orderedInset_scaledAnchors_near
    (o b A a c p : ℕ) (hb : 0<b)
    (ha : Nat.dist (o+b*a) p≤A*b) (hc : Nat.dist (o+b*c) p≤A*b) :
    Nat.dist a c≤2*A := by
  have hAC : Nat.dist (o+b*a) (o+b*c)≤2*(A*b) := by
    unfold Nat.dist at ha hc ⊢
    omega
  have hEq : Nat.dist (o+b*a) (o+b*c)=b*Nat.dist a c := by
    unfold Nat.dist
    rw [Nat.add_sub_add_left,Nat.add_sub_add_left,←Nat.mul_sub,←Nat.mul_sub,←Nat.mul_add]
  rw [hEq,show 2*(A*b)=b*(2*A) by ring] at hAC
  exact Nat.le_of_mul_le_mul_left hAC hb

theorem orderedInsetAnchors_match_src_height (n : ℕ) (i : OrderedRectBond n n) :
    (orderedInsetBondAnchor i).1=((orderedRectBondSrc i).1.val,(orderedRectBondSrc i).2.val) := by
  rcases i with ⟨x,y⟩|⟨x,y⟩ <;> rfl

theorem orderedPeriodicNeighborRegion_disjoint
    {L M n : ℕ} (b o A : ℕ) (hb : 0<b) (h : o+b*(n+1)≤L)
    (hLo : A*b≤o) (hHi : o+b*(n+1)+A*b<L)
    {i j : OrderedRectBond n n} (hSep : j∉orderedInsetTypedConflict n A i) :
    Disjoint (orderedPeriodicNeighborRegion M L n b o A hb h i)
      (orderedPeriodicNeighborRegion M L n b o A hb h j) := by
  apply Set.disjoint_left.mpr
  intro z hi hj
  let x := orderedPhysicalAnchorCoord b o i hb h
  let y := orderedPhysicalAnchorCoord b o j hb h
  have hBounds (k : OrderedRectBond n n) (a : Bool) :
      A*b≤(orderedPhysicalAxis a (orderedPhysicalAnchorCoord b o k hb h)).val ∧
      (orderedPhysicalAxis a (orderedPhysicalAnchorCoord b o k hb h)).val+A*b<L := by
    cases a
    · change A*b≤o+b*(orderedRectBondSrc k).2.val ∧
        o+b*(orderedRectBondSrc k).2.val+A*b<L
      have hpos := Nat.mul_le_mul_left b (orderedRectBondSrc k).2.isLt.le
      omega
    · change A*b≤o+b*(orderedRectBondSrc k).1.val ∧
        o+b*(orderedRectBondSrc k).1.val+A*b<L
      have hpos := Nat.mul_le_mul_left b (orderedRectBondSrc k).1.isLt.le
      omega
  have hX : disorderedCoordinateDistance .periodic x.1 z.1.1≤A*b :=
    (le_max_left _ _).trans hi
  have hY : disorderedCoordinateDistance .periodic x.2 z.1.2≤A*b :=
    (le_max_right _ _).trans hi
  have hU : disorderedCoordinateDistance .periodic y.1 z.1.1≤A*b :=
    (le_max_left _ _).trans hj
  have hV : disorderedCoordinateDistance .periodic y.2 z.1.2≤A*b :=
    (le_max_right _ _).trans hj
  have hDX := orderedPeriodicInsetCoord_distance _ _ _ (hBounds i true).1 (hBounds i true).2 hX
  have hDY := orderedPeriodicInsetCoord_distance _ _ _ (hBounds i false).1 (hBounds i false).2 hY
  have hDU := orderedPeriodicInsetCoord_distance _ _ _ (hBounds j true).1 (hBounds j true).2 hU
  have hDV := orderedPeriodicInsetCoord_distance _ _ _ (hBounds j false).1 (hBounds j false).2 hV
  have h₁ := orderedInset_scaledAnchors_near o b A
    (orderedRectBondSrc i).1.val (orderedRectBondSrc j).1.val z.1.1.val hb hDX hDU
  have h₂ := orderedInset_scaledAnchors_near o b A
    (orderedRectBondSrc i).2.val (orderedRectBondSrc j).2.val z.1.2.val hb hDY hDV
  apply hSep
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [orderedInsetAnchors_match_src_height,orderedInsetAnchors_match_src_height]
  exact ⟨h₁.trans (by omega),h₂.trans (by omega)⟩

end TFIMCKG
