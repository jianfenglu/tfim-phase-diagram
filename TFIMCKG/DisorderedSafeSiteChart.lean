module
public import TFIMCKG.DisorderedTouchedBondLedger
/-! Geometric derivation of the exact local physical data from a metric
ball and its retained pins: every touched bond stays on the safe
side, and the unpinned crossing bonds originate on the radius-L shell. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {L : ℕ}

def disorderedLocalFreeSites (U : Finset (Site L)) (dist : Site L→Site L→ℕ)
    (x : U) (radius : ℕ) (T : Finset U) : Finset U :=
  Finset.univ.filter (fun y : U=>dist x.1 y.1≤radius ∧ y∉T)

def disorderedLocalCollar (U : Finset (Site L)) (dist : Site L→Site L→ℕ)
    (x : U) (radius : ℕ) : Finset U :=
  Finset.univ.filter (fun y : U=>dist x.1 y.1=radius+1)

theorem disorderedLocalFreeSites_mem (U : Finset (Site L)) (dist : Site L→Site L→ℕ)
    (x y : U) (radius : ℕ) (T : Finset U) :
    y∈disorderedLocalFreeSites U dist x radius T ↔ dist x.1 y.1≤radius ∧ y∉T := by
  simp [disorderedLocalFreeSites]

theorem disorderedLocalCollar_mem (U : Finset (Site L)) (dist : Site L→Site L→ℕ)
    (x y : U) (radius : ℕ) :
    y∈disorderedLocalCollar U dist x radius ↔ dist x.1 y.1=radius+1 := by
  simp [disorderedLocalCollar]

theorem disorderedLocalFreeSites_separated (bnd : Boundary) (U : Finset (Site L))
    (dist : Site L→Site L→ℕ) (x : U) (radius : ℕ) (T : Finset U)
    (hNbr : ∀ e∈bonds L bnd,∀ u∈e,∀ v∈e,dist x.1 v≤dist x.1 u+1)
    (hSafe : ∀ z,dist x.1 z≤radius+1→z∈U) :
    ∀ e∈disorderedTouchedBonds bnd ((disorderedLocalFreeSites U dist x radius T).image Subtype.val),
      e⊆U := by
  intro f hf z hz
  let e : DisorderedTouchedIndex bnd U (disorderedLocalFreeSites U dist x radius T) := ⟨f,hf⟩
  obtain ⟨y,hy⟩ := disorderedTouched_has_free e
  apply hSafe
  have hN := hNbr f (Finset.mem_filter.mp hf).1 y.1.1 hy z hz
  have hR := ((disorderedLocalFreeSites_mem U dist x y.1 radius T).1 y.2).1
  omega

theorem disorderedLocalCross_on_shell (bnd : Boundary) (U : Finset (Site L))
    (dist : Site L→Site L→ℕ) (x : U) (radius : ℕ) (T : Finset U)
    (hNbr : ∀ e∈bonds L bnd,∀ u∈e,∀ v∈e,dist x.1 v≤dist x.1 u+1)
    (hSafe : ∀ z,dist x.1 z≤radius+1→z∈U) :
    let P := disorderedLocalFreeSites U dist x radius T
    let hSep := disorderedLocalFreeSites_separated bnd U dist x radius T hNbr hSafe
    ∀ e : DisorderedTouchedCollar bnd U P hSep T,
      dist x.1 (disorderedTouchedIn bnd U P hSep e.1).1.1=radius ∧
      (disorderedTouchedOut bnd U P hSep e.1).1∈disorderedLocalCollar U dist x radius := by
  intro P hSep e
  let u := disorderedTouchedIn bnd U P hSep e.1
  let v := disorderedTouchedOut bnd U P hSep e.1
  have hPair : e.1.1.1={u.1.1,v.1.1} := disorderedTouched_cross_pair bnd U P hSep e.1
  have hu : u.1.1∈e.1.1.1 := by rw [hPair];simp
  have hv : v.1.1∈e.1.1.1 := by rw [hPair];simp
  have he : e.1.1.1∈bonds L bnd := (Finset.mem_filter.mp e.1.1.2).1
  have hz := hNbr e.1.1.1 he u.1.1 hu v.1.1 hv
  have hNear : dist x.1 u.1.1≤radius :=
    ((disorderedLocalFreeSites_mem U dist x u.1 radius T).1 u.2).1
  have hFar : radius<dist x.1 v.1.1 := by
    by_contra! h
    exact v.2 ((disorderedLocalFreeSites_mem U dist x v.1 radius T).2 ⟨h,e.2⟩)
  refine ⟨?_,?_⟩
  · change dist x.1 u.1.1=radius
    omega
  · exact (disorderedLocalCollar_mem U dist x v.1 radius).2 (by omega)

end TFIMCKG
