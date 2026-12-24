module
public import TFIMCKG.SpinBallGrowth
public import Mathlib.Combinatorics.SimpleGraph.Prod
import all TFIMCKG.SpinCutGeometry

/-! Exact shell bound in the dynamical TFIM graph: no injectivity radius
assumptions, even for the smallest tori. A geodesic on each coordinate
cannot reverse its step; the product metric is the sum. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {L : ℕ}

def exteriorTiltCoordinateGraph (L : ℕ) (b : Boundary) : SimpleGraph (Fin L) where
  Adj x y := x≠y ∧ coordinateNeighbor b x y=true
  symm := ⟨fun {x y} h => ⟨h.1.symm,by
    have he : coordinateNeighbor b y x=coordinateNeighbor b x y := by
      cases b <;> simp [coordinateNeighbor,or_comm]
    exact he.trans h.2⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem exterior_tilt_graph_boxProd (L : ℕ) (b : Boundary) :
    tfimCutGraph L b=(exteriorTiltCoordinateGraph L b).boxProd (exteriorTiltCoordinateGraph L b) := by
  ext x y
  change (adjacent b x y=true) ↔ _
  simp only [SimpleGraph.boxProd_adj,exteriorTiltCoordinateGraph,adjacent, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, ne_eq, Prod.ext_iff]
  tauto

private theorem exterior_tilt_coord_reachable (b : Boundary) (x y : Fin L) :
    (exteriorTiltCoordinateGraph L b).Reachable x y := by
  have h := tfimCutGraph_reachable b (x,x) (y,x)
  rw [exterior_tilt_graph_boxProd] at h
  exact (SimpleGraph.reachable_boxProd.mp h).1

theorem exterior_tilt_dist_add_coordinates (b : Boundary) (x y : Site L) :
    (tfimCutGraph L b).dist x y =
      (exteriorTiltCoordinateGraph L b).dist x.1 y.1+
      (exteriorTiltCoordinateGraph L b).dist x.2 y.2 := by
  apply ENat.natCast_inj.mp
  rw [Nat.cast_add, (tfimCutGraph_reachable b x y).coe_dist_eq_edist,
    (exterior_tilt_coord_reachable b x.1 y.1).coe_dist_eq_edist,
    (exterior_tilt_coord_reachable b x.2 y.2).coe_dist_eq_edist,
    exterior_tilt_graph_boxProd,SimpleGraph.edist_boxProd]

private def exteriorTiltCoordStep (d : Bool) (x : Fin L) : Fin L :=
  if d then cutNext x else cutPrev x

private theorem exterior_tilt_coord_step_inv (x : Fin L) (d : Bool) :
    exteriorTiltCoordStep (!d) (exteriorTiltCoordStep d x)=x := by
  have hL := x.isLt
  cases d <;> simp only [Bool.not_false,Bool.not_true,exteriorTiltCoordStep,ite_true,ite_false,
    Bool.false_eq_true]
  · apply Fin.ext
    rw [cutNext_val,cutPrev_val]
    split <;> split <;> omega
  · apply Fin.ext
    rw [cutPrev_val,cutNext_val]
    split <;> split <;> omega

private inductive ExteriorTiltStraight (b : Boundary) (d : Bool) : ℕ→Fin L→Fin L→Prop
  | nil (x : Fin L) : ExteriorTiltStraight b d 0 x x
  | cons {n x z y} (h : (exteriorTiltCoordinateGraph L b).Adj x z)
      (hz : exteriorTiltCoordStep d x=z) (tail : ExteriorTiltStraight b d n z y) :
      ExteriorTiltStraight b d (n+1) x y

private theorem exterior_tilt_straight_bound {b : Boundary} {d : Bool} {n : ℕ} {x y : Fin L}
    (h : ExteriorTiltStraight b d n x y) : (exteriorTiltCoordinateGraph L b).dist x y≤n := by
  induction h with
  | nil => simp
  | @cons n x z y e _ _ ih =>
    have hd := (exterior_tilt_coord_reachable b x z).dist_triangle_left y
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at hd
    omega

private theorem exterior_tilt_straight_finish {b : Boundary} {d : Bool} {n : ℕ} {x y : Fin L}
    (h : ExteriorTiltStraight b d n x y) :
    (exteriorTiltCoordStep d)^[n] x=y := by
  induction h with
  | nil => rfl
  | cons _ hz _ ih => rw [Function.iterate_succ_apply,hz,ih]

private theorem exterior_tilt_straight_prepend {b : Boundary} {n : ℕ} {x z y : Fin L}
    (w d : Bool) (e : (exteriorTiltCoordinateGraph L b).Adj x z)
    (hdir : exteriorTiltCoordStep w x=z)
    (h : ExteriorTiltStraight b d n z y)
    (hmin : (exteriorTiltCoordinateGraph L b).dist x y=n+1) :
    ∃ d', ExteriorTiltStraight b d' (n+1) x y := by
  by_cases he : d=w
  · subst d
    exact ⟨w,.cons e hdir h⟩
  cases h with
  | nil => exact ⟨w,.cons e hdir (.nil _)⟩
  | @cons m z z' y ez hdz tail =>
    have hv : d = !w := by cases d <;> cases w <;> simp_all
    have hreturn : z'=x := by
      rw [←hdz,←hdir,hv,exterior_tilt_coord_step_inv]
    have hshort : (exteriorTiltCoordinateGraph L b).dist x y≤m := by
      simpa only [hreturn] using exterior_tilt_straight_bound tail
    omega

private theorem exterior_tilt_straight_geodesic {b : Boundary} {x y : Fin L}
    (p : (exteriorTiltCoordinateGraph L b).Walk x y)
    (h : p.length = (exteriorTiltCoordinateGraph L b).dist x y) :
    ∃ d, ExteriorTiltStraight b d p.length x y := by
  induction p with
  | nil => exact ⟨true,.nil _⟩
  | @cons x z y e q ih =>
    have hf : ((exteriorTiltCoordinateGraph L b).dist x z)=1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr e
    have h₁ := (exterior_tilt_coord_reachable b x z).dist_triangle_left y
    have h₂ := SimpleGraph.dist_le q
    rw [←h,hf,SimpleGraph.Walk.length_cons] at h₁
    obtain ⟨d,hd⟩ := ih (by omega)
    have h' : (exteriorTiltCoordinateGraph L b).dist x y=q.length+1 := by
      rw [←h,SimpleGraph.Walk.length_cons]
    obtain hNext|hPrev := coordinateNeighbor_cut_cases b e.2
    · exact exterior_tilt_straight_prepend true d e (by simpa [exteriorTiltCoordStep] using hNext.symm) hd h'
    · exact exterior_tilt_straight_prepend false d e (by simpa [exteriorTiltCoordStep] using hPrev.symm) hd h'

theorem exterior_tilt_coordinate_shell_card (b : Boundary) (x : Fin L) (r : ℕ) :
    ((Finset.univ : Finset (Fin L)).filter fun y=>(exteriorTiltCoordinateGraph L b).dist x y=r).card≤2 := by
  let F (d : Bool) := (exteriorTiltCoordStep d)^[r] x
  apply (Finset.card_le_card (t:=(Finset.univ : Finset Bool).image F) ?_).trans
    (Finset.card_image_le.trans (by simp))
  intro y hy
  have h := (Finset.mem_filter.mp hy).2
  obtain ⟨p,hp⟩ := (exterior_tilt_coord_reachable b x y).exists_walk_length_eq_dist
  obtain ⟨d,hd⟩ := exterior_tilt_straight_geodesic p hp
  rw [hp,h] at hd
  exact Finset.mem_image.mpr ⟨d,Finset.mem_univ _,exterior_tilt_straight_finish hd⟩

/-- Uniform cardinality linear in the true graph radius, even past wrap.
The harmless bound 4(r+1) avoids special treatment at radius zero. -/
theorem exterior_tilt_tfim_shell_card (b : Boundary) (x : Site L) (r : ℕ) :
    ((Finset.univ : Finset (Site L)).filter fun y=>(tfimCutGraph L b).dist x y=r).card≤4*(r+1) := by
  let F (x : Fin L) (k : ℕ) :=
    (Finset.univ : Finset (Fin L)).filter fun y=>(exteriorTiltCoordinateGraph L b).dist x y=k
  let B (k : ℕ) := F x.1 k ×ˢ F x.2 (r-k)
  have hsub :
      ((Finset.univ : Finset (Site L)).filter fun y=>(tfimCutGraph L b).dist x y=r)
        ⊆ (Finset.range (r+1)).biUnion B := by
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    rw [exterior_tilt_dist_add_coordinates] at h
    let k := (exteriorTiltCoordinateGraph L b).dist x.1 y.1
    have hk : k<r+1 := by unfold k; omega
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold k; omega⟩⟩⟩
  calc
    _ ≤ ((Finset.range (r+1)).biUnion B).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (r+1)).card*4 :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun k _=>by
        rw [Finset.card_product]
        exact Nat.mul_le_mul (exterior_tilt_coordinate_shell_card b x.1 k)
          (exterior_tilt_coordinate_shell_card b x.2 (r-k)))
    _ = _ := by simp [Nat.mul_comm]

theorem exterior_tilt_tfim_annulus_card (b : Boundary) (x : Site L) (r w : ℕ) :
    ((Finset.univ : Finset (Site L)).filter fun y=>
      r≤(tfimCutGraph L b).dist x y ∧ (tfimCutGraph L b).dist x y<r+w).card
        ≤4*w*(r+w+1) := by
  let B (k : ℕ) := (Finset.univ : Finset (Site L)).filter fun y=>(tfimCutGraph L b).dist x y=r+k
  have hsub : ((Finset.univ : Finset (Site L)).filter fun y=>
      r≤(tfimCutGraph L b).dist x y ∧ (tfimCutGraph L b).dist x y<r+w)
        ⊆ (Finset.range w).biUnion B := by
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    let k := (tfimCutGraph L b).dist x y-r
    have hk : k<w := by unfold k; omega
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold k; omega⟩⟩
  calc
    _ ≤ ((Finset.range w).biUnion B).card := Finset.card_le_card hsub
    _ ≤ (Finset.range w).card*(4*(r+w+1)) := by
      apply Finset.card_biUnion_le_card_mul
      intro k hk
      have hk' := Finset.mem_range.mp hk
      apply (exterior_tilt_tfim_shell_card b x (r+k)).trans
      exact Nat.mul_le_mul_left 4 (by omega)
    _ = _ := by simp [Nat.mul_left_comm, Nat.mul_comm]

end TFIMCKG
