module
public import TFIMCKG.OrderedPhysicalFourBandAvoidance
public import TFIMCKG.OrderedPlanarCrossingIntersection

/-! Actual full-block square for the slow Gaussian generator witness.
The only stochastic suppliers are the four Born band failure
bounds; neither orthogonal intersection nor ball avoidance is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Matrix

def orderedInsetHorizontal (q : ℕ) : Set (Set (OrderedMeasuredBoard q)) :=
  orderedPhysicalCrossingPaths (tfimCutGraph q .free)
    (fun x=>x.1.val=0) (fun x=>x.1.val=q-1)

def orderedInsetVertical (q : ℕ) : Set (Set (OrderedMeasuredBoard q)) :=
  orderedPhysicalCrossingPaths (tfimCutGraph q .free)
    (fun x=>x.2.val=0) (fun x=>x.2.val=q-1)

def orderedInsetHorizontalBand (q lo hi : ℕ) : Bool→Set (Set (OrderedMeasuredBoard q)) :=
  orderedPhysicalBand (orderedInsetHorizontal q) false lo hi

def orderedInsetVerticalBand (q lo hi : ℕ) : Bool→Set (Set (OrderedMeasuredBoard q)) :=
  orderedPhysicalBand (orderedInsetVertical q) true lo hi

theorem orderedInset_orthogonal_intersect (q : ℕ) :
    ∀ P∈orderedInsetHorizontal q,∀ T∈orderedInsetVertical q,∃ z,z∈P∧z∈T := by
  let c (p : Site q) := (p.1.val,p.2.val)
  have hInj : Function.Injective c := by
    intro a b h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hG : ∀ {a b : Site q},(tfimCutGraph q .free).Adj a b→ orderedSquareGridAdjacent (c a) (c b) := by
    intro a b h
    change adjacent .free a b=true at h
    simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h.2 with ⟨he,hs⟩|⟨he,hs⟩
    · exact Or.inr ⟨congrArg Fin.val he,(of_decide_eq_true hs)⟩
    · exact Or.inl ⟨congrArg Fin.val he,(of_decide_eq_true hs)⟩
  exact orderedPhysicalCrossingPaths_orthogonal_intersect (tfimCutGraph q .free) c hInj hG (q-1) (q-1)
    (fun x=>by change x.1.val≤q-1; have := x.1.isLt; omega)
    (fun x=>by change x.2.val≤q-1; have := x.2.isLt; omega)

end TFIMCKG
