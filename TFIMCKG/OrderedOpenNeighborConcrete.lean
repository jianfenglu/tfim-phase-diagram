module
public import TFIMCKG.OrderedPeriodicNeighborSeparation
public import TFIMCKG.OrderedCenteredOpenSupChart

/-! The open-boundary neighboring comparison roots share the
literal geometric anchor construction, but use the free metric.
Separation follows directly in natural coordinates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedOpenPhysicalAnchor_near_block {L n : ℕ} (b o M : ℕ) (hb : 0<b)
    (h : o+b*(n+1)≤L) (i : OrderedRectBond n n) (t : Bool) (x : Site L)
    (hx : x∈orderedMeasuredBlock L b (n+1) o (if t then orderedRectBondDst i else orderedRectBondSrc i)) :
    orderedTrotterSupMetric .free (orderedPhysicalAnchorCoord b o i hb h,(0:Fin (M+1))) (x,0)≤2*b := by
  let k := orderedRectBondSrc i
  let u := if t then orderedRectBondDst i else k
  have h12 : k.1.val≤u.1.val ∧ u.1.val≤k.1.val+1 ∧
      k.2.val≤u.2.val ∧ u.2.val≤k.2.val+1 := by
    cases t
    · simp [u]
    · have hp := orderedRectBond_forward i
      change (k.1=(orderedRectBondDst i).1∧k.2.val+1=(orderedRectBondDst i).2.val)∨
        (k.2=(orderedRectBondDst i).2∧k.1.val+1=(orderedRectBondDst i).1.val) at hp
      change k.1.val≤(orderedRectBondDst i).1.val ∧ (orderedRectBondDst i).1.val≤k.1.val+1 ∧
        k.2.val≤(orderedRectBondDst i).2.val ∧ (orderedRectBondDst i).2.val≤k.2.val+1
      rcases hp with ⟨he,hp⟩|⟨he,hp⟩
      · have := congrArg Fin.val he
        omega
      · have := congrArg Fin.val he
        omega
  have hB := (Finset.mem_filter.mp hx).2
  change o+b*u.1.val≤x.1.val ∧ x.1.val<o+b*(u.1.val+1) ∧
    o+b*u.2.val≤x.2.val ∧ x.2.val<o+b*(u.2.val+1) at hB
  have hC (s v p : ℕ) (hsv : s≤v) (hvs : v≤s+1)
      (hv : o+b*v≤p ∧ p<o+b*(v+1)) : Nat.dist (o+b*s) p≤2*b := by
    have h₁ := Nat.mul_le_mul_left b hsv
    have h₂ := Nat.mul_le_mul_left b (Nat.succ_le_succ hvs)
    have he : b*(s+1+1)=b*s+2*b := by ring
    change b*(v+1)≤b*(s+1+1) at h₂
    unfold Nat.dist
    omega
  change max (Nat.dist (o+b*k.1.val) x.1.val) (Nat.dist (o+b*k.2.val) x.2.val)≤2*b
  exact max_le (hC _ _ _ h12.1 h12.2.1 ⟨hB.1,hB.2.1⟩)
    (hC _ _ _ h12.2.2.1 h12.2.2.2 hB.2.2)

def orderedOpenNeighborRegion (M L n b o A : ℕ) (hb : 0<b) (h : o+b*(n+1)≤L)
    (i : OrderedRectBond n n) : Set (FKTrotterVertex L M) :=
  {z | orderedTrotterSupMetric .free (orderedPhysicalAnchorCoord b o i hb h,0) z≤A*b}

theorem orderedOpenNeighborRegion_disjoint
    {L M n : ℕ} (b o A : ℕ) (hb : 0<b) (h : o+b*(n+1)≤L)
    {i j : OrderedRectBond n n} (hSep : j∉orderedInsetTypedConflict n A i) :
    Disjoint (orderedOpenNeighborRegion M L n b o A hb h i)
      (orderedOpenNeighborRegion M L n b o A hb h j) := by
  apply Set.disjoint_left.mpr
  intro z hi hj
  let x := orderedPhysicalAnchorCoord b o i hb h
  let y := orderedPhysicalAnchorCoord b o j hb h
  have hX : Nat.dist x.1.val z.1.1.val≤A*b := (le_max_left _ _).trans hi
  have hY : Nat.dist x.2.val z.1.2.val≤A*b := (le_max_right _ _).trans hi
  have hU : Nat.dist y.1.val z.1.1.val≤A*b := (le_max_left _ _).trans hj
  have hV : Nat.dist y.2.val z.1.2.val≤A*b := (le_max_right _ _).trans hj
  have h₁ := orderedInset_scaledAnchors_near o b A
    (orderedRectBondSrc i).1.val (orderedRectBondSrc j).1.val z.1.1.val hb hX hU
  have h₂ := orderedInset_scaledAnchors_near o b A
    (orderedRectBondSrc i).2.val (orderedRectBondSrc j).2.val z.1.2.val hb hY hV
  apply hSep
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [orderedInsetAnchors_match_src_height,orderedInsetAnchors_match_src_height]
  exact ⟨h₁.trans (by omega),h₂.trans (by omega)⟩

theorem orderedOpenCenterFits_mono {L : ℕ} {x : Site L} {R R' : ℕ}
    (h : OrderedOpenCenterFits x R') (hR : R≤R') : OrderedOpenCenterFits x R :=
  ⟨hR.trans h.left,hR.trans h.bottom,(Nat.add_le_add_left hR _).trans_lt h.right,
    (Nat.add_le_add_left hR _).trans_lt h.top⟩

theorem orderedOpenNeighbor_anchor_fits
    {L n : ℕ} (b o A : ℕ) (hb : 0<b) (h : o+b*(n+1)≤L)
    (hLo : A*b≤o) (hHi : o+b*(n+1)+A*b<L)
    (i : OrderedRectBond n n) :
    OrderedOpenCenterFits (orderedPhysicalAnchorCoord b o i hb h) (A*b) := by
  have hx := Nat.mul_le_mul_left b (orderedRectBondSrc i).1.isLt.le
  have hy := Nat.mul_le_mul_left b (orderedRectBondSrc i).2.isLt.le
  constructor <;> first
  | change A*b≤o+b*(orderedRectBondSrc i).1.val; omega
  | change A*b≤o+b*(orderedRectBondSrc i).2.val; omega
  | change o+b*(orderedRectBondSrc i).1.val+A*b<L; omega
  | change o+b*(orderedRectBondSrc i).2.val+A*b<L; omega

end TFIMCKG
