module
public import TFIMCKG.OrderedCenteredRationalBoxEmbedding
public import TFIMCKG.OrderedHardRectPhysicalDLRChart

/-! Common rational readout for arbitrary lower-u hard-pin interior
rectangles, registering their literal old hard-pin coordinates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical NNReal BigOperators

abbrev OrderedHardRectOuterSite (n h R : ℕ) :=
  OrderedRectOuter (orderedHardRectDLRCore n h R)

abbrev OrderedHardRectSplitSite (n h R : ℕ) := OrderedRectSite n h⊕OrderedHardRectOuterSite n h R

def orderedHardRectSplitPhysical {n h R : ℕ} (fit : OrderedHardRectFits n h R) (x : OrderedHardRectSplitSite n h R) : ℤ×ℤ :=
  orderedCenteredPhysicalSite R (orderedHardRectDLRVertexEquiv fit x)

theorem orderedHardRectSplitPhysical_inj {n h R : ℕ} (fit : OrderedHardRectFits n h R) :
    Function.Injective (orderedHardRectSplitPhysical fit) :=
  (orderedCenteredPhysicalSite_inj R).comp (orderedHardRectDLRVertexEquiv fit).injective

def orderedHardRectRationalPad {n h R : ℕ} (fit : OrderedHardRectFits n h R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedHardRectSplitSite n h R)) : OrderedGlobalRationalPath :=
  fun z=>if hz : ∃ x,orderedHardRectSplitPhysical fit x=z.1 then X (hz.choose,z.2) else pad

theorem orderedHardRectRationalPad_measurable {n h R : ℕ} (fit : OrderedHardRectFits n h R) (pad : Bool) :
    Measurable (orderedHardRectRationalPad fit pad) := by
  apply Measurable.of_eval
  intro z
  unfold orderedHardRectRationalPad
  split_ifs with hz
  · exact measurable_pi_apply _
  · exact measurable_const

theorem orderedHardRectRationalPad_read {n h R : ℕ} (fit : OrderedHardRectFits n h R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedHardRectSplitSite n h R))
    (x : OrderedHardRectSplitSite n h R) (t : OrderedWorldlineRationalTime) :
    orderedHardRectRationalPad fit pad X (orderedHardRectSplitPhysical fit x,t)=X (x,t) := by
  unfold orderedHardRectRationalPad
  have hx : ∃ y,orderedHardRectSplitPhysical fit y=orderedHardRectSplitPhysical fit x := ⟨x,rfl⟩
  rw [dite_eq_left hx]
  rw [orderedHardRectSplitPhysical_inj fit hx.choose_spec]

def orderedHardRectInnerRational (n h : ℕ) (X : OrderedGlobalRationalPath) :
    OrderedRationalRodArray (OrderedRectSite n h) :=
  fun q=>X (orderedHardRectInnerPhysical (n:=n) (h:=h) q.1,q.2)

def orderedHardRectCollarRational (n h : ℕ) (X : OrderedGlobalRationalPath) :
    OrderedRationalRodArray (OrderedHardPinRectCollar n h) :=
  fun q=>X (orderedHardPinRectOuter n h q.1,q.2)

theorem orderedHardRectInnerRational_pad {n h R : ℕ} (fit : OrderedHardRectFits n h R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedHardRectSplitSite n h R)) :
    orderedHardRectInnerRational n h (orderedHardRectRationalPad fit pad X) =
      fun q=>X (.inl q.1,q.2) := by
  funext q
  have he : orderedHardRectSplitPhysical fit (.inl q.1)=orderedHardRectInnerPhysical (n:=n) (h:=h) q.1 :=
    orderedHardRectDLR_innerPhysical fit q.1
  unfold orderedHardRectInnerRational
  rw [← he,orderedHardRectRationalPad_read]

theorem orderedHardRectCollarRational_pad {n h R : ℕ} (fit : OrderedHardRectFits n h R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedHardRectSplitSite n h R)) :
    orderedHardRectCollarRational n h (orderedHardRectRationalPad fit pad X) =
      fun q=>X (.inr (orderedHardRectDLRExit fit q.1),q.2) := by
  funext q
  have he : orderedHardRectSplitPhysical fit (.inr (orderedHardRectDLRExit fit q.1)) =
      orderedHardPinRectOuter n h q.1 :=
    orderedHardRectDLR_exitPhysical fit q.1
  unfold orderedHardRectCollarRational
  rw [← he,orderedHardRectRationalPad_read]

abbrev OrderedHardRectOutsideGlobal (n h : ℕ) :=
  {z : ℤ×ℤ // z ∉ Set.range (orderedHardRectInnerPhysical (n:=n) (h:=h))}

def orderedHardRectOutsideRational (n h : ℕ) (X : OrderedGlobalRationalPath) :
    OrderedRationalRodArray (OrderedHardRectOutsideGlobal n h) :=
  fun q=>X (q.1.val,q.2)

def orderedHardRectOuterOnlyPad {n h R : ℕ} (fit : OrderedHardRectFits n h R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedHardRectOuterSite n h R)) :
    OrderedRationalRodArray (OrderedHardRectOutsideGlobal n h) :=
  fun z=>if hz : ∃ x,orderedHardRectSplitPhysical fit (.inr x)=z.1.val then X (hz.choose,z.2) else pad

theorem orderedHardRectOutsideRational_pad {n h R : ℕ} (fit : OrderedHardRectFits n h R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedHardRectSplitSite n h R)) :
    orderedHardRectOutsideRational n h (orderedHardRectRationalPad fit pad X) =
      orderedHardRectOuterOnlyPad fit pad (fun q=>X (.inr q.1,q.2)) := by
  funext z
  unfold orderedHardRectOutsideRational orderedHardRectRationalPad orderedHardRectOuterOnlyPad
  by_cases hy : ∃ x,orderedHardRectSplitPhysical fit (.inr x)=z.1.val
  · have hx : ∃ x,orderedHardRectSplitPhysical fit x=z.1.val := ⟨.inr hy.choose,hy.choose_spec⟩
    rw [dite_eq_left hx,dite_eq_left hy]
    have hc : hx.choose = Sum.inr hy.choose :=
      orderedHardRectSplitPhysical_inj fit (hx.choose_spec.trans hy.choose_spec.symm)
    rw [hc]
  · have hx : ¬ ∃ x,orderedHardRectSplitPhysical fit x=z.1.val := by
      rintro ⟨x|y,hh⟩
      · exact z.1.property ⟨x,(orderedHardRectDLR_innerPhysical fit x).symm.trans hh⟩
      · exact hy ⟨y,hh⟩
    rw [dite_eq_right hx,dite_eq_right hy]

theorem orderedHardRectOuterOnlyPad_measurable {n h R : ℕ} (fit : OrderedHardRectFits n h R) (pad : Bool) :
    Measurable (orderedHardRectOuterOnlyPad fit pad) := by
  apply Measurable.of_eval
  intro z
  unfold orderedHardRectOuterOnlyPad
  split_ifs with hz
  · exact measurable_pi_apply _
  · exact measurable_const

end TFIMCKG
