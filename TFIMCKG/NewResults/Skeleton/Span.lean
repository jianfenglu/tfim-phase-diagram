module

public import TFIMCKG.NewResults.Skeleton.Localization
import Mathlib.Data.Int.Interval

/-!
# Horizontal span of a projected component

Appendix J.2.3, L4904. Walks take place on the projected graph, so a
change of time at a common spatial site is allowed. A lift with zero
horizontal winding has one horizontal coordinate per projected site.
Each forward seam it crosses uses an integer between the extrema,
excluding the right endpoint.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {w h M : ℕ}
    {P : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool}

/-- Signed horizontal displacement on one oriented mesh bond. -/
def horizontalStep : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → ℤ
  | .inl (.inl _,_) => 1
  | _ => 0

/-- Integer displacement of a walk on the projection of a physical shape. -/
inductive ProjectedWalk
    (P : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool) :
    CylinderVertex w h → CylinderVertex w h → ℤ → Prop
  | bond (e) (he : P e = true) :
    ProjectedWalk P (graphFKSrc cylinderSrc e).1 (graphFKDst cylinderDst e).1 (horizontalStep e)
  | nil (x) : ProjectedWalk P x x 0
  | rev {x y l} (p : ProjectedWalk P x y l) : ProjectedWalk P y x (-l)
  | append {x y z l m} (p : ProjectedWalk P x y l) (q : ProjectedWalk P y z m) :
    ProjectedWalk P x z (l + m)

def ZeroHorizontalWinding
    (P : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool) : Prop :=
  ∀ x l, ProjectedWalk P x x l → l = 0

variable {x y : CylinderVertex w h} {l m : ℤ}

theorem ProjectedWalk.unique_length (hp : ZeroHorizontalWinding P)
    (p : ProjectedWalk P x y l) (q : ProjectedWalk P x y m) : l = m := by
  have ht := hp _ _ (p.append q.rev)
  omega

theorem ProjectedWalk.horizontal [NeZero w] (p : ProjectedWalk P x y l) :
    y.1 = x.1 + l • (1 : Fin w) := by
  induction p with
  | bond e he =>
    rcases e with ⟨u | v,t⟩ | v
    · change finRotate w u.1 = u.1 + (1:ℤ) • (1 : Fin w)
      rw [one_smul,finRotate_apply]
    · change v.1 = v.1 + (0:ℤ) • (1 : Fin w)
      simp
    · change v.1.1 = v.1.1 + (0:ℤ) • (1 : Fin w)
      simp
  | nil => simp
  | rev _ ih => rw [ih,neg_smul,add_neg_cancel_right]
  | append _ _ ih ij => rw [ij,ih,add_smul,add_assoc]

theorem exists_projectedWalk_of_connected {u v : GraphFKVertex (CylinderVertex w h) M}
    (hp : fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P u v) :
    ∃ l, ProjectedWalk P u.1 v.1 l := by
  induction hp with
  | rel a b hab =>
    obtain ⟨e,he,rfl,rfl⟩ := hab
    exact ⟨_,.bond _ he⟩
  | refl x => exact ⟨_,.nil _⟩
  | symm _ _ _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,p.rev⟩
  | trans _ _ _ _ _ ih ij =>
    obtain ⟨_,p⟩ := ih
    obtain ⟨_,q⟩ := ij
    exact ⟨_,p.append q⟩

def horizontalLevels
    (P : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool)
    (x : CylinderVertex w h) : Set ℤ := {l | ∃ y, ProjectedWalk P x y l}

theorem ZeroHorizontalWinding.finite_levels (hp : ZeroHorizontalWinding P)
    (x : CylinderVertex w h) : (horizontalLevels P x).Finite := by
  have he : horizontalLevels P x = ⋃ y, {l | ProjectedWalk P x y l} := by
    ext
    simp [horizontalLevels]
  rw [he]
  exact Set.finite_iUnion fun _ => Set.Subsingleton.finite fun _ ha _ hb =>
    ProjectedWalk.unique_length hp ha hb

theorem ZeroHorizontalWinding.extrema (hp : ZeroHorizontalWinding P)
    (x : CylinderVertex w h) : ∃ a b, a ∈ horizontalLevels P x ∧ b ∈ horizontalLevels P x ∧
      ∀ l ∈ horizontalLevels P x, a ≤ l ∧ l ≤ b := by
  have hn : (horizontalLevels P x).Nonempty := ⟨0,x,.nil _⟩
  obtain ⟨a,ha,ht⟩ := Set.exists_min_image _ id (hp.finite_levels x) hn
  obtain ⟨b,hb,hu⟩ := Set.exists_max_image _ id (hp.finite_levels x) hn
  exact ⟨a,b,ha,hb,fun l hl => ⟨ht l hl,hu l hl⟩⟩

theorem horizontal_span_ge [NeZero w] {z : CylinderVertex w h}
    (hc : ∀ v ∈ shapeVertices (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P,
      ∃ l, ProjectedWalk P z v.1 l)
    {a b : ℤ} (hL : ∀ l ∈ horizontalLevels P z, a ≤ l ∧ l ≤ b) :
    (w:ℤ) - missedCuts horizontalCut P ≤ b-a := by
  let R := (Finset.univ : Finset (Fin w)).filter fun i => ¬ avoidsCut (horizontalCut i) P
  have hr : R ⊆ (Finset.Ico a b).image (fun l => z.1 + l • (1:Fin w)) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    unfold avoidsCut at hi'
    push Not at hi'
    obtain ⟨e,he,ht⟩ := hi'
    obtain ⟨l,p⟩ := hc _ ⟨e,he,Or.inl rfl⟩
    have hn := (hL _ ⟨_,p⟩).1
    have hm := (hL _ ⟨_,p.append (.bond e he)⟩).2
    have hx := p.horizontal
    rcases e with ⟨⟨x,y⟩ | v,t⟩ | v
    · simp [horizontalCut] at ht
      subst x
      exact Finset.mem_image.mpr ⟨l,Finset.mem_Ico.mpr ⟨hn,
        Int.lt_of_add_one_le hm⟩,hx.symm⟩
    · simp [horizontalCut] at ht
    · simp [horizontalCut] at ht
  have hab : a ≤ b := le_trans (hL _ ⟨_,.nil _⟩).1 (hL _ ⟨_,.nil _⟩).2
  have hl := (Finset.card_le_card hr).trans Finset.card_image_le
  have hadd : missedCuts horizontalCut P + R.card = w := by
    rw [missedCuts,show R = Finset.univ.filter (fun i => ¬ avoidsCut (horizontalCut i) P) from rfl,Finset.card_filter_add_card_filter_not,
      Finset.card_univ,Fintype.card_fin]
  rw [Int.card_Ico] at hl
  omega

/-- Every shape in a realization of nonzero mass admits the same span
estimate, provided the horizontal winding of that shape vanishes. -/
theorem transverseSkeleton_span [NeZero w] {K g : ℝ} {F}
    (hf : transverseSkeleton K g M w h F ≠ 0) (hP : P ∈ F)
    (hp : ZeroHorizontalWinding P) :
    ∃ x a b, a ∈ horizontalLevels P x ∧ b ∈ horizontalLevels P x ∧
      (∀ l ∈ horizontalLevels P x, a ≤ l ∧ l ≤ b) ∧
      (w:ℤ) - missedCuts horizontalCut P ≤ b-a := by
  obtain ⟨-,ht,hc⟩ := (compatibleShapes_of_mass_ne_zero hf).1 P hP
  obtain ⟨e,he⟩ := exists_edge_of_seamCharge_ne_zero ht
  let u := graphFKSrc cylinderSrc e
  obtain ⟨a,b,ha,hb,hl⟩ := hp.extrema u.1
  exact ⟨_,a,b,ha,hb,hl,horizontal_span_ge (fun v hv =>
    exists_projectedWalk_of_connected (hc u ⟨e,he,Or.inl rfl⟩ v hv)) hl⟩

end TFIMCKG
