module

public import TFIMCKG.NewResults.Walls.Action
public import TFIMCKG.NewResults.Walls.Grid
import TFIMCKG.CriticalSimonTorusEmbedding
import TFIMCKG.SpinCutGeometry
import Mathlib.Data.Set.Insert

/-!
# Directed contributions of the square Trotter graph

For the overlap cost in K.4.2, first sum over interior sites, then
over ordered neighbors. A spatial bond contributes in both directions.
A temporal loop is retained even at a one-slot mesh.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L M : ℕ} {b : Boundary}

theorem sum_adjacent_eq_sum_bonds (b : Boundary) (f : Site L → Site L → ℝ) :
    (∑ x, ∑ y, if adjacent b x y then f x y else 0) =
      ∑ e : SpinSpatialBond L b, (f (spinSpatialSrc e) (spinSpatialDst e) +
        f (spinSpatialDst e) (spinSpatialSrc e)) := by
  let P := Finset.univ.filter (fun xy : Site L × Site L => adjacent b xy.1 xy.2)
  let E := fun xy : Site L × Site L => ({xy.1,xy.2} : Finset (Site L))
  let F (xy : Site L × Site L) := f xy.1 xy.2
  have hs : (∑ x, ∑ y, if adjacent b x y then f x y else 0) = ∑ p ∈ P, F p := by
    rw [Finset.sum_filter,Fintype.sum_prod_type (fun a : Site L × Site L =>
      if adjacent b a.1 a.2 then F a else 0)]
  rw [hs,← Finset.sum_fiberwise_of_maps_to
    (show ∀ p ∈ P, E p ∈ bonds L b from fun _ => Finset.mem_image_of_mem E),
    Finset.sum_subtype (bonds L b) (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun e _ => ?_
  let i := spinSpatialSrc e
  let j := spinSpatialDst e
  have h : adjacent b i j = true := simonSpatial_adjacent_of_bond e
  have hn : i ≠ j := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hp : P.filter (fun p => E p = e.val) = {(i,j),(j,i)} := by
    ext ⟨x,y⟩
    have he : E (x,y) = e.val ↔ x = i ∧ y = j ∨ x = j ∧ y = i := by
      rw [show e.val = {i,j} from fkSpatialEdgePair_unordered e,← Finset.coe_inj]
      simp only [E,Finset.coe_insert,Finset.coe_singleton,Set.pair_eq_pair_iff]
    simp only [P,Finset.mem_filter,Finset.mem_univ,true_and,he,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq]
    refine and_iff_right_of_imp ?_
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact h
    · rw [adjacent_symm_cut]
      exact h
  rw [hp,Finset.sum_pair (by simp [hn])]

/-- Interaction of two adjacent trajectories, including the slot length. -/
def traceProduct (K : ℝ) (x y : SlabTrace M) :=
  ∑ t : Fin (M+1), K / (↑(M+1 : ℕ) : ℝ) * spin (x t) * spin (y t)

theorem traceProduct_comm (K : ℝ) (x y : SlabTrace M) :
    traceProduct K x y = traceProduct K y x :=
  Finset.sum_congr rfl fun _ _ => by ring

/-- Field of a fixed all-plus rod. -/
def traceField (K : ℝ) (x : SlabTrace M) :=
  ∑ t : Fin (M+1), K / (↑(M+1 : ℕ) : ℝ) * spin (x t)

variable (K g : ℝ) (D : Finset (Site L)) (p : Site L → ℝ) (z : Site L → SlabTrace M)

def wallNeighbor (i j : Site L) :=
  if j ∈ D then traceProduct K (z i) (z j) / 2 else traceField K (z i) * p j

def wallSite (b : Boundary) (i : Site L) :=
  rodTimeAction g (z i) + ∑ j, if adjacent b i j then wallNeighbor K D p z i j else 0

private theorem wallSpatial_pair (i j : Site L) :
    (∑ t : Fin (M+1), K / (↑(M+1 : ℕ) : ℝ) *
      wallEntry (graphPinColumns M D) (p ∘ Prod.fst) (Function.uncurry z) (i,t) (j,t)) =
      if i ∈ D then wallNeighbor K D p z i j else 0 := by
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;>
    simp [wallEntry,wallNeighbor,traceProduct,traceField,graphPinColumns,hi,hj,
      Finset.sum_div,Finset.sum_mul,Function.uncurry,mul_div_assoc, mul_assoc]

private theorem wallTime_pair (i : Site L) :
    (∑ t : Fin (M+1), trotterTemporalIsing (g / (↑(M+1 : ℕ) : ℝ)) *
      (wallEntry (graphPinColumns M D) (p ∘ Prod.fst) (Function.uncurry z) (i,t) (i,t+1) +
        wallEntry (graphPinColumns M D) (p ∘ Prod.fst) (Function.uncurry z) (i,t+1) (i,t))) =
      if i ∈ D then rodTimeAction g (z i) else 0 := by
  by_cases hi : i ∈ D
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [wallEntry,graphPinColumns,hi,Function.uncurry]
    ring
  · simp [wallEntry,graphPinColumns,hi]

theorem wallAction_eq_sum_wallSite (b : Boundary) :
    wallAction (fkTrotterSrc (b := b)) fkTrotterDst (fkTrotterCoupling K g)
      (graphPinColumns M D) (p ∘ Prod.fst) (Function.uncurry z) =
      ∑ i ∈ D, wallSite K g D p z b i := by
  let f (i j : Site L) := if i ∈ D then wallNeighbor K D p z i j else 0
  have hs : (∑ i ∈ D, ∑ j, if adjacent b i j then wallNeighbor K D p z i j else 0) =
      ∑ e : SpinSpatialBond L b, (f (spinSpatialSrc e) (spinSpatialDst e) +
        f (spinSpatialDst e) (spinSpatialSrc e)) := by
    rw [← sum_adjacent_eq_sum_bonds,← Finset.sum_filter_of_ne (s := Finset.univ)
      (p := fun i => i ∈ D) (by intro i _ h; by_contra hi; simp [f,hi] at h)]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [f,hi]
  simp only [wallSite,Finset.sum_add_distrib]
  rw [add_comm (∑ i ∈ D, _),hs]
  rw [wallAction,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type (α₁ := Site L)]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·)
      (wallSpatial_pair K D p z (spinSpatialSrc e) (spinSpatialDst e))
      (wallSpatial_pair K D p z (spinSpatialDst e) (spinSpatialSrc e))
  · conv_rhs => rw [← show Finset.univ.filter (fun i => i ∈ D) = D by ext; simp,Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => wallTime_pair g D p z i

/-- Signed face value on a spatial column. -/
def wallPin (U V : Finset (Site L)) (s : ℝ) (i : Site L) :=
  (if i ∈ U then (1 : ℝ) else 0) + if i ∈ V then s else 0

def wallGridLog (b : Boundary) (K g : ℝ) (M : ℕ) (D U V : Finset (Site L)) (s : ℝ) :=
  logMeanExp (fun z : Site L → SlabTrace M => ∑ i ∈ D, wallSite K g D (wallPin U V s) z b i)

theorem wallGridLog_eq (b : Boundary) (M : ℕ) (U V : Finset (Site L)) (s : ℝ) :
    wallGridLog b K g M D U V s =
      logMeanExp (wallAction (fkTrotterSrc (b := b)) fkTrotterDst (fkTrotterCoupling K g)
        (graphPinColumns M D) (wallPin U V s ∘ Prod.fst)) := by
  exact logMeanExp_equiv (Equiv.curry (Site L) (Fin (M+1)) Bool).symm _ _ fun z =>
    (wallAction_eq_sum_wallSite K g D (wallPin U V s) z b).symm

theorem rodGridWall_eq_log (b : Boundary) (M : ℕ) (S U V : Finset (Site L)) :
    rodGridWall b K g M S U V =
      wallGridLog b K g M (S \ (U ∪ V)) U V 1 - wallGridLog b K g M (S \ (U ∪ V)) U V (-1) := by
  have hp : (graphPinColumns M U).piecewise (1 : FKTrotterVertex L M → ℝ) 0 +
      (graphPinColumns M V).piecewise 1 0 = wallPin U V 1 ∘ Prod.fst := by
    funext x
    simp [graphPinColumns,wallPin,Finset.piecewise]
  have hm : (graphPinColumns M U).piecewise (1 : FKTrotterVertex L M → ℝ) 0 +
      -(graphPinColumns M V).piecewise 1 0 = wallPin U V (-1) ∘ Prod.fst := by
    funext x
    simp [graphPinColumns,wallPin,Finset.piecewise]
    split <;> simp
  rw [rodGridWall,overlapWallCost_eq_action,hp,hm,wallGridLog_eq,wallGridLog_eq]

end TFIMCKG
