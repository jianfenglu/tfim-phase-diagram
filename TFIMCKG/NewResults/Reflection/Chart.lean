module

public import TFIMCKG.NewResults.Reflection.Vertical

/-!
# Integer coordinates for projections with no horizontal winding

Appendix J.3.2, L4992–4996. The horizontal coordinate of a visited
site is well defined after fixing one origin. Its range is finite and
the extrema differ by at least the number of seams crossed.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open SpatialGrid
open scoped Classical Fin.NatCast

variable {w h M : ℕ} {P Q : CylinderShape w h M}
    {x y : CylinderVertex w h}

/-- The relevant properties of an individual charged shape. -/
structure ChargedTrace (P : CylinderShape w h M) : Prop where
  odd : ∃ a n : ℤ, Odd n ∧ traceDisplacement P a (n*h)
  connected : ∀ x y, visitsRod x P → visitsRod y P → ∃ l, ProjectedWalk P x y l

theorem chargedTrace_of_skeleton [NeZero w] [NeZero h] {K g : ℝ} {F} (hf : transverseSkeleton K g M w h F ≠ 0)
    (hP : P ∈ F) : ChargedTrace P := by
  obtain ⟨hp,ht,hc⟩ := (compatibleShapes_of_mass_ne_zero hf).1 P hP
  refine ⟨exists_odd_vertical_trace hp ht,?_⟩
  rintro x y ⟨t,ht⟩ ⟨s,hs⟩
  exact exists_projectedWalk_of_connected (hc (x,t) ht (y,s) hs)

theorem ChargedTrace.vertical [NeZero h] (hp : ChargedTrace P) :
    ∃ a b, traceDisplacement P a b ∧ b ≠ 0 := by
  obtain ⟨a,n,hn,ht⟩ := hp.odd
  exact ⟨a,n*h,ht,mul_ne_zero (by rw [Int.odd_iff] at hn; omega) (by exact_mod_cast NeZero.ne h)⟩

theorem ChargedTrace.nonempty [NeZero h] (hp : ChargedTrace P) : ∃ x, visitsRod x P := by
  by_contra! hn
  have hz {x y : CylinderVertex w h} {a b : ℤ} (p : TraceWalk P x y a b) : b = 0 := by
    induction p with
    | north x he => exact (hn x he.visits.1).elim
    | east | nil => rfl
    | rev _ ih => simp [ih]
    | append _ _ ih ij => simp [ih,ij]
  obtain ⟨_,_,⟨_,p⟩,he⟩ := hp.vertical
  exact he (hz p)

theorem ProjectedWalk.visits_iff {a : ℤ} (p : ProjectedWalk P x y a) :
    visitsRod x P ↔ visitsRod y P := by
  induction p with
  | bond e he =>
    exact iff_of_true ⟨_,e,he,.inl rfl⟩ ⟨_,e,he,.inr rfl⟩
  | nil => rfl
  | rev _ ih => exact ih.symm
  | append _ _ ih ij => exact ih.trans ij

variable [NeZero w]

structure HorizontalChart (P : CylinderShape w h M) where
  pos : CylinderVertex w h → ℤ
  residue : ∀ x, visitsRod x P → pos x • (1:Fin w) = x.1
  step : ∀ x y a, visitsRod x P → ProjectedWalk P x y a → pos y = pos x + a

theorem ChargedTrace.chart [NeZero h] (hp : ChargedTrace P) (hz : ZeroHorizontalWinding P) :
    Nonempty (HorizontalChart P) := by
  obtain ⟨o,ho⟩ := hp.nonempty
  let p (x) := if hx : visitsRod x P then (hp.connected o x ho hx).choose else 0
  have hs (x) (hx : visitsRod x P) : ProjectedWalk P o x (p x) := by
    rw [show p x = _ from dite_eq_left hx]
    exact (hp.connected o x ho hx).choose_spec
  refine ⟨fun x => (o.1.val:ℤ) + p x,?_,?_⟩
  · intro x hx
    rw [add_smul,natCast_zsmul,nsmul_one,Fin.cast_val_eq_self]
    exact (hs x hx).horizontal.symm
  · intro x y a hx hxy
    rw [add_assoc]
    exact congrArg _ (ProjectedWalk.unique_length hz (hs y (hxy.visits_iff.mp hx))
      ((hs x hx).append hxy))

theorem HorizontalChart.extrema [NeZero h] (A : HorizontalChart P) (hp : ChargedTrace P) :
    ∃ x y, visitsRod x P ∧ visitsRod y P ∧
      (∀ z, visitsRod z P → A.pos x ≤ A.pos z ∧ A.pos z ≤ A.pos y) ∧
      (w:ℤ) - missedCuts horizontalCut P ≤ A.pos y - A.pos x := by
  let S := Finset.univ.filter fun x => visitsRod x P
  have hs (z) : z ∈ S ↔ visitsRod z P := by simp [S]
  obtain ⟨o,ho⟩ := hp.nonempty
  have hn : S.Nonempty := ⟨o,(hs o).mpr ho⟩
  obtain ⟨x,hx,ha⟩ := S.exists_min_image A.pos hn
  obtain ⟨y,hy,hb⟩ := S.exists_max_image A.pos hn
  have hx' := (hs _).mp hx
  refine ⟨x,y,hx',(hs _).mp hy,fun z hz =>
    ⟨ha z ((hs _).mpr hz),hb z ((hs _).mpr hz)⟩,?_⟩
  have hc (v) (hv : v ∈ shapeVertices (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P) :=
    hp.connected x v.1 hx' ⟨v.2,hv⟩
  have hL : ∀ l ∈ horizontalLevels P x, 0 ≤ l ∧ l ≤ A.pos y - A.pos x := by
    rintro l ⟨z,p⟩
    have hz := (hs _).mpr (p.visits_iff.mp hx')
    have hm := ha z hz
    have hn := hb z hz
    rw [A.step _ _ _ hx' p] at hm hn
    omega
  simpa only [sub_zero] using horizontal_span_ge hc hL

theorem HorizontalChart.east (A : HorizontalChart P) (he : usesRowBond P x) :
    A.pos ((rectangle w h).X x) = A.pos x + 1 :=
  A.step _ _ _ he.visits.1 (TraceWalk.east x he).projected

theorem HorizontalChart.north (A : HorizontalChart P) (he : usesColumnBond P x) :
    A.pos ((rectangle w h).Y x) = A.pos x := by
  simpa using A.step _ _ _ he.visits.1 (TraceWalk.north x he).projected

theorem HorizontalChart.join (A : HorizontalChart P) (hp : ChargedTrace P)
    (hx : visitsRod x P) (hy : visitsRod y P) :
    ∃ b, TraceWalk P x y (A.pos y - A.pos x) b := by
  obtain ⟨a,p⟩ := hp.connected x y hx hy
  rw [A.step _ _ _ hx p,add_sub_cancel_left]
  exact p.trace

end TFIMCKG
