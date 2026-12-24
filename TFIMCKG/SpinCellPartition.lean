module
public import TFIMCKG.SpinBallGrowth

/-! # A bounded-overlap physical partition for the critical CKG sweep
Partition each coordinate into length-r intervals and append the short
remainder to the last interval. Core cells then contain between r² and 4r²
sites. The diameter and padded-overlap bounds use the actual graph metric,
also on a periodic square.
-/
@[expose] public noncomputable section
namespace TFIMCKG

open scoped BigOperators
variable {L r : ℕ}

/-- Labels are the nonempty full intervals in each direction. The last label
also owns the trailing sites when the side length is not divisible by r. -/
abbrev SpinCellLabel (L r : ℕ) := Fin (L/r) × Fin (L/r)

private theorem cellCount_pos (hr : 0 < r) (hrL : r ≤ L) : 0 < L/r := Nat.div_pos hrL hr

def spinAxisLabel (hr : 0 < r) (hrL : r ≤ L) (i : Fin L) : Fin (L/r) :=
  ⟨min (i.val/r) (L/r-1),by have h:=cellCount_pos hr hrL; omega⟩

def spinCellLabel (hr : 0 < r) (hrL : r ≤ L) (x : Site L) : SpinCellLabel L r :=
  (spinAxisLabel hr hrL x.1,spinAxisLabel hr hrL x.2)

def spinCellCore (hr : 0 < r) (hrL : r ≤ L) (u : SpinCellLabel L r) : Finset (Site L) :=
  Finset.univ.filter (fun x => spinCellLabel hr hrL x=u)

@[simp] theorem mem_spinCellCore (hr : 0 < r) (hrL : r ≤ L) (x : Site L) (u : SpinCellLabel L r) :
    x ∈ spinCellCore hr hrL u ↔ spinCellLabel hr hrL x = u := by
  simp [spinCellCore]

theorem spinAxisAnchor_shift_lt (k : Fin (L/r)) (a : Fin r) : k.val*r+a.val<L := by
  have h := Nat.mul_le_mul_right r (Nat.succ_le_of_lt k.isLt)
  have h' := Nat.div_mul_le_self L r
  rw [Nat.succ_mul] at h
  omega

def spinAxisEmbed (k : Fin (L/r)) (a : Fin r) : Fin L :=
  ⟨k.val*r+a.val, spinAxisAnchor_shift_lt k a⟩

private theorem axisLabel_embed (hr : 0 < r) (hrL : r ≤ L) (k : Fin (L/r)) (a : Fin r) :
    spinAxisLabel hr hrL (spinAxisEmbed k a) = k := by
  apply Fin.ext
  have he : (k.val*r+a.val)/r = k.val := by
    rw [Nat.mul_comm k.val r,Nat.mul_add_div hr, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  change min ((k.val*r+a.val)/r) (L/r-1) = _
  rw [he,min_eq_left (by have h:=k.isLt; omega)]

private theorem axisLabel_bounds (hr : 0 < r) (hrL : r ≤ L) (i : Fin L) :
    (spinAxisLabel hr hrL i).val*r ≤ i.val ∧ i.val < (spinAxisLabel hr hrL i).val*r+2*r := by
  let q := i.val/r
  let m := L/r
  have hq : q ≤ m := Nat.div_le_div_right i.isLt.le
  have hqt : q*r ≤ i.val := Nat.div_mul_le_self _ _
  have hlt : i.val < (q+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self q)
  have hm : 0 < m := cellCount_pos hr hrL
  change min q (m-1)*r ≤ i.val ∧ i.val < min q (m-1)*r+2*r
  refine ⟨(Nat.mul_le_mul_right r (min_le_left _ _)).trans hqt,?_⟩
  have hq' : q+1 ≤ min q (m-1)+2 := by omega
  have h' := Nat.mul_le_mul_right r hq'
  rw [Nat.add_mul (min q (m-1)) 2] at h'
  exact hlt.trans_le h'

theorem spinCellCore_card_lower (hr : 0 < r) (hrL : r ≤ L) (u : SpinCellLabel L r) :
    r^2 ≤ (spinCellCore hr hrL u).card := by
  let f (a : Fin r × Fin r) : Site L := (spinAxisEmbed u.1 a.1,spinAxisEmbed u.2 a.2)
  have hi : Function.Injective f := by
    intro a b he
    have h1 := congrArg (fun v : Site L => v.1.val) he
    have h2 := congrArg (fun v : Site L => v.2.val) he
    change u.1.val*r+a.1.val = u.1.val*r+b.1.val at h1
    change u.2.val*r+a.2.val = u.2.val*r+b.2.val at h2
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h1)) (Fin.ext (Nat.add_left_cancel h2))
  have hmap : (Finset.univ : Finset (Fin r × Fin r)).image f ⊆ spinCellCore hr hrL u := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    apply (mem_spinCellCore _ _ _ _).mpr
    exact Prod.ext (axisLabel_embed hr hrL _ _) (axisLabel_embed hr hrL _ _)
  have hh := Finset.card_le_card hmap
  rw [Finset.card_image_of_injective _ hi] at hh
  simpa [pow_two] using hh

theorem spinCellCore_card_upper (hr : 0 < r) (hrL : r ≤ L) (u : SpinCellLabel L r) :
    (spinCellCore hr hrL u).card ≤ (2*r)^2 := by
  let f (x : Site L) : ℕ × ℕ := (x.1.val-u.1.val*r,x.2.val-u.2.val*r)
  let I := Finset.range (2*r)
  have hbounds {x : Site L} (hx : x ∈ spinCellCore hr hrL u) :
      (u.1.val*r ≤ x.1.val ∧ x.1.val < u.1.val*r+2*r) ∧
      (u.2.val*r ≤ x.2.val ∧ x.2.val < u.2.val*r+2*r) := by
    have h := (mem_spinCellCore _ _ _ _).mp hx
    have hx1 : spinAxisLabel hr hrL x.1 = u.1 := congrArg Prod.fst h
    have hx2 : spinAxisLabel hr hrL x.2 = u.2 := congrArg Prod.snd h
    simpa only [← hx1,← hx2] using And.intro (axisLabel_bounds hr hrL x.1) (axisLabel_bounds hr hrL x.2)
  have hm : (↑(spinCellCore hr hrL u) : Set (Site L)).MapsTo f (I ×ˢ I : Finset _) := by
    intro x hx
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hbounds hx
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [f];omega),Finset.mem_range.mpr (by dsimp [f];omega)⟩
  have hinj : Set.InjOn f (↑(spinCellCore hr hrL u)) := by
    intro x hx y hy he
    obtain ⟨⟨h1,_⟩,⟨h2,_⟩⟩ := hbounds hx
    obtain ⟨⟨g1,_⟩,⟨g2,_⟩⟩ := hbounds hy
    have p := congrArg Prod.fst he
    have q := congrArg Prod.snd he
    dsimp [f] at p q
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa [I,pow_two] using Finset.card_le_card_of_injOn f hm hinj


private theorem axis_walk_length (b : Boundary) (a v : Fin L) (k : ℕ) (hk : a.val+k<L) :
    (tfimCutGraph L b).dist (a,v) (⟨a.val+k,hk⟩,v) ≤ k ∧
    (tfimCutGraph L b).dist (v,a) (v,⟨a.val+k,hk⟩) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let G := tfimCutGraph L b
    have hk' : a.val+k<L := by omega
    let i : Fin L := ⟨a.val+k,hk'⟩
    let j : Fin L := ⟨a.val+(k+1),hk⟩
    obtain ⟨h1,h2⟩ := ih hk'
    have hn : i.val+1 = j.val := by dsimp [i,j]; omega
    have hij : i ≠ j := by intro h; have h' := congrArg Fin.val h; omega
    have hc : coordinateNeighbor b i j = true := by
      cases b <;> simp only [coordinateNeighbor,decide_eq_true_eq]
      · exact Or.inl hn
      · exact Or.inl (by rw [hn,Nat.mod_eq_of_lt j.isLt])
    have ha : G.Adj (i,v) (j,v) := by change adjacent _ _ _ = true; simp [adjacent,hij,hc]
    have hb : G.Adj (v,i) (v,j) := by change adjacent _ _ _ = true; simp [adjacent,hij,hc]
    constructor
    · exact (tfimCutGraph_reachable b (a,v) (i,v)).dist_triangle_left (j,v) |>.trans
        (add_le_add h1 (SimpleGraph.dist_eq_one_iff_adj.mpr ha).le)
    · exact (tfimCutGraph_reachable b (v,a) (v,i)).dist_triangle_left (v,j) |>.trans
        (add_le_add h2 (SimpleGraph.dist_eq_one_iff_adj.mpr hb).le)

/-- Bottom-left corner of a cell. -/
def spinCellAnchor (hr : 0 < r) (u : SpinCellLabel L r) : Site L :=
  (spinAxisEmbed u.1 ⟨0,hr⟩,spinAxisEmbed u.2 ⟨0,hr⟩)

theorem spinCellAnchor_dist_lt (b : Boundary) (hr : 0 < r) (hrL : r ≤ L)
    (u : SpinCellLabel L r) {x : Site L} (hx : x ∈ spinCellCore hr hrL u) :
    (tfimCutGraph L b).dist (spinCellAnchor hr u) x < 4*r := by
  let a := spinCellAnchor hr u
  have hu := (mem_spinCellCore _ _ _ _).mp hx
  have he {v : Fin L} {k : Fin (L/r)} (h : spinAxisLabel hr hrL v=k) :
      (spinAxisEmbed k ⟨0,hr⟩).val ≤ v.val ∧ v.val < (spinAxisEmbed k ⟨0,hr⟩).val+2*r := by
    simpa [← h,spinAxisEmbed] using axisLabel_bounds hr hrL v
  obtain ⟨h1,h1'⟩ := he (show spinAxisLabel hr hrL x.1=u.1 from congrArg Prod.fst hu)
  obtain ⟨h2,h2'⟩ := he (show spinAxisLabel hr hrL x.2=u.2 from congrArg Prod.snd hu)
  change a.1.val ≤ x.1.val at h1
  change a.2.val ≤ x.2.val at h2
  change x.1.val < a.1.val+2*r at h1'
  change x.2.val < a.2.val+2*r at h2'
  let k := x.1.val-a.1.val
  let l := x.2.val-a.2.val
  have hk : a.1.val+k=x.1.val := Nat.add_sub_of_le h1
  have hl : a.2.val+l=x.2.val := Nat.add_sub_of_le h2
  have h₁ := (axis_walk_length b a.1 a.2 k (hk ▸ x.1.isLt)).1
  have h₂ := (axis_walk_length b a.2 x.1 l (hl ▸ x.2.isLt)).2
  rw [show (⟨a.1.val+k,hk ▸ x.1.isLt⟩:Fin L) = x.1 from Fin.ext hk] at h₁
  rw [show (⟨a.2.val+l,hl ▸ x.2.isLt⟩:Fin L) = x.2 from Fin.ext hl] at h₂
  exact ((tfimCutGraph_reachable b a (x.1,a.2)).dist_triangle_left x).trans_lt
    ((add_le_add h₁ h₂).trans_lt (by omega))

/-- Enlarged support of the local CKG cell term. -/
def spinCellPadded (b : Boundary) (hr : 0 < r) (hrL : r ≤ L) (u : SpinCellLabel L r) :
    Finset (Site L) :=
  (spinCellCore hr hrL u).biUnion (fun x => spinLightConeBall b x r)

theorem spinCellPadded_dist_lt (b : Boundary) (hr : 0 < r) (hrL : r ≤ L)
    {u : SpinCellLabel L r} {z : Site L} (hz : z ∈ spinCellPadded b hr hrL u) :
    (tfimCutGraph L b).dist (spinCellAnchor hr u) z < 5*r := by
  obtain ⟨x,hx,hz'⟩ := Finset.mem_biUnion.mp hz
  have h1 := spinCellAnchor_dist_lt b hr hrL u hx
  have h2 := (mem_spinLightConeBall_iff_dist b x z _).mp hz'
  exact ((tfimCutGraph_reachable b (spinCellAnchor hr u) x).dist_triangle_left z).trans_lt (by omega)

theorem spinCellPadded_overlap_near (b : Boundary) (hr : 0 < r) (hrL : r ≤ L)
    {u v : SpinCellLabel L r} (huv : ¬ Disjoint (spinCellPadded b hr hrL u) (spinCellPadded b hr hrL v))
    {y : Site L} (hy : y ∈ spinCellCore hr hrL v) :
    y ∈ spinLightConeBall b (spinCellAnchor hr u) (14*r) := by
  obtain ⟨z,hzu,hzv⟩ := Finset.not_disjoint_iff.mp huv
  have h1 := spinCellPadded_dist_lt b hr hrL hzu
  have h2 := spinCellPadded_dist_lt b hr hrL hzv
  rw [SimpleGraph.dist_comm] at h2
  have h3 := spinCellAnchor_dist_lt b hr hrL v hy
  have h4 := (tfimCutGraph_reachable b (spinCellAnchor hr u) z).dist_triangle_left (spinCellAnchor hr v)
  have h5 := (tfimCutGraph_reachable b (spinCellAnchor hr u) (spinCellAnchor hr v)).dist_triangle_left y
  exact (mem_spinLightConeBall_iff_dist _ _ _ _).mpr (by omega)

/-- A fixed padded cell intersects at most 29² padded cells, including itself.
The estimate holds even on short periodic squares. -/
theorem spinCellPadded_overlap_card (b : Boundary) (hr : 0 < r) (hrL : r ≤ L) (u : SpinCellLabel L r) :
    ((Finset.univ : Finset (SpinCellLabel L r)).filter (fun v =>
      ¬ Disjoint (spinCellPadded b hr hrL u) (spinCellPadded b hr hrL v))).card ≤ 29^2 := by
  let I := (Finset.univ : Finset (SpinCellLabel L r)).filter (fun v =>
      ¬ Disjoint (spinCellPadded b hr hrL u) (spinCellPadded b hr hrL v))
  let X := Finset.univ.filter (fun y : Site L => spinCellLabel hr hrL y ∈ I)
  have hsub : X ⊆ spinLightConeBall b (spinCellAnchor hr u) (14*r) := by
    intro y hy
    have hi := (Finset.mem_filter.mp hy).2
    have hd := (Finset.mem_filter.mp hi).2
    exact spinCellPadded_overlap_near b hr hrL hd ((mem_spinCellCore _ _ _ _).mpr rfl)
  have hpack : I.card*r^2 ≤ X.card := by
    calc
      _ = ∑ _v ∈ I, r^2 := by simp
      _ ≤ ∑ v ∈ I, (spinCellCore hr hrL v).card := Finset.sum_le_sum (fun v _ => spinCellCore_card_lower hr hrL v)
      _ = _ := Finset.sum_card_fiberwise_eq_card_filter Finset.univ I (spinCellLabel hr hrL)
  have hcard := (hpack.trans (Finset.card_le_card hsub)).trans
    (card_spinLightConeBall_le_square b (spinCellAnchor hr u) (14*r))
  have hrad : 2*(14*r)+1 ≤ 29*r := by omega
  have hfin := hcard.trans (Nat.pow_le_pow_left hrad 2)
  rw [Nat.mul_pow] at hfin
  exact Nat.le_of_mul_le_mul_right hfin (Nat.pow_pos hr)
end TFIMCKG
