module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-! Spatial carrier and nearest-neighbor bonds of the manuscript (§1). -/

@[expose] public section

namespace TFIMCKG

/-- The sites of an `L × L` box in a fixed coordinate chart. -/
abbrev Site (L : ℕ) := Fin L × Fin L

/-- The free square and the geometrically periodic square. Evenness of the side
length is a premise of the classification, not of the periodic graph. -/
inductive Boundary
  | free
  | periodic
  deriving DecidableEq

/-- Distance one along a coordinate, using wraparound only for periodic boundaries. -/
def coordinateNeighbor {L : ℕ} (b : Boundary) (i j : Fin L) : Bool :=
  match b with
  | .free => decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | .periodic => decide ((i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val)

/-- Undirected nearest-neighbor relation in the square or torus. -/
def adjacent {L : ℕ} (b : Boundary) (x y : Site L) : Bool :=
  decide (x ≠ y) &&
    ((decide (x.1 = y.1) && coordinateNeighbor b x.2 y.2) ||
     (decide (x.2 = y.2) && coordinateNeighbor b x.1 y.1))

/-- Unordered edges. Taking the image identifies the two orientations and, on
the small periodic square, requires no additional convention. -/
def bonds (L : ℕ) (b : Boundary) : Finset (Finset (Site L)) :=
  ((Finset.univ : Finset (Site L × Site L)).filter (fun xy => adjacent b xy.1 xy.2)).image
    (fun xy => {xy.1, xy.2})

theorem card_site (L : ℕ) : Fintype.card (Site L) = L ^ 2 := by
  simp [Site, pow_two]

theorem card_bond {L : ℕ} {b : Boundary} {edge : Finset (Site L)}
    (h : edge ∈ bonds L b) : edge.card = 2 := by
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
  have ha : adjacent b x y = true := (Finset.mem_filter.mp hxy).2
  have hn : x ≠ y := by
    intro he
    subst y
    simp [adjacent] at ha
  simp [hn]

end TFIMCKG
