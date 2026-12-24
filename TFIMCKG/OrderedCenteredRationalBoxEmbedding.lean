module
public import TFIMCKG.OrderedActualRationalLocalKernel

/-! One common rational-coordinate lattice path space for growing
centered boxes. Outside padding is deterministic and never reads an
interior path. The fixed local observation and collar use literal
physical integer coordinates, independent of the outer box radius. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical NNReal BigOperators

abbrev OrderedGlobalRationalPath := OrderedRationalRodArray (ℤ×ℤ)

abbrev OrderedCenteredOuterSite (r R : ℕ) :=
  OrderedRectOuter (orderedCenteredDLRCore r R)

abbrev OrderedCenteredSplitSite (r R : ℕ) := Site (2*r+1)⊕OrderedCenteredOuterSite r R

def orderedCenteredSplitPhysical {r R : ℕ} (h : r<R) (x : OrderedCenteredSplitSite r R) : ℤ×ℤ :=
  orderedCenteredPhysicalSite R (orderedCenteredDLRVertexEquiv h x)

theorem orderedCenteredSplitPhysical_inj {r R : ℕ} (h : r<R) :
    Function.Injective (orderedCenteredSplitPhysical h) :=
  (orderedCenteredPhysicalSite_inj R).comp (orderedCenteredDLRVertexEquiv h).injective

def orderedCenteredRationalPad {r R : ℕ} (h : r<R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedCenteredSplitSite r R)) : OrderedGlobalRationalPath :=
  fun z=>if hz : ∃ x,orderedCenteredSplitPhysical h x=z.1 then X (hz.choose,z.2) else pad

theorem orderedCenteredRationalPad_measurable {r R : ℕ} (h : r<R) (pad : Bool) :
    Measurable (orderedCenteredRationalPad h pad) := by
  apply Measurable.of_eval
  intro z
  unfold orderedCenteredRationalPad
  split_ifs with hz
  · exact measurable_pi_apply _
  · exact measurable_const

theorem orderedCenteredRationalPad_read {r R : ℕ} (h : r<R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedCenteredSplitSite r R))
    (x : OrderedCenteredSplitSite r R) (t : OrderedWorldlineRationalTime) :
    orderedCenteredRationalPad h pad X (orderedCenteredSplitPhysical h x,t)=X (x,t) := by
  unfold orderedCenteredRationalPad
  have hx : ∃ y,orderedCenteredSplitPhysical h y=orderedCenteredSplitPhysical h x := ⟨x,rfl⟩
  rw [dite_eq_left hx]
  rw [orderedCenteredSplitPhysical_inj h hx.choose_spec]

def orderedCenteredInnerRational (r : ℕ) (X : OrderedGlobalRationalPath) :
    OrderedRationalRodArray (Site (2*r+1)) :=
  fun q=>X (orderedCenteredPhysicalSite r q.1,q.2)

def orderedCenteredCollarRational (r : ℕ) (X : OrderedGlobalRationalPath) :
    OrderedRationalRodArray (CriticalSquareExit r) :=
  fun q=>X (orderedSparseCenteredExterior r q.1,q.2)

theorem orderedCenteredInnerRational_pad {r R : ℕ} (h : r<R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedCenteredSplitSite r R)) :
    orderedCenteredInnerRational r (orderedCenteredRationalPad h pad X) =
      fun q=>X (.inl q.1,q.2) := by
  funext q
  have he : orderedCenteredSplitPhysical h (.inl q.1)=orderedCenteredPhysicalSite r q.1 :=
    orderedCenteredDLR_innerPhysical h q.1
  unfold orderedCenteredInnerRational
  rw [← he,orderedCenteredRationalPad_read]

theorem orderedCenteredCollarRational_pad {r R : ℕ} (h : r<R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedCenteredSplitSite r R)) :
    orderedCenteredCollarRational r (orderedCenteredRationalPad h pad X) =
      fun q=>X (.inr (orderedCenteredDLRExit h q.1),q.2) := by
  funext q
  have he : orderedCenteredSplitPhysical h (.inr (orderedCenteredDLRExit h q.1)) =
      orderedSparseCenteredExterior r q.1 :=
    orderedCenteredDLR_exitPhysical h q.1
  unfold orderedCenteredCollarRational
  rw [← he,orderedCenteredRationalPad_read]

abbrev OrderedCenteredOutsideGlobal (r : ℕ) :=
  {z : ℤ×ℤ // z ∉ Set.range (orderedCenteredPhysicalSite r)}

def orderedCenteredOutsideRational (r : ℕ) (X : OrderedGlobalRationalPath) :
    OrderedRationalRodArray (OrderedCenteredOutsideGlobal r) :=
  fun q=>X (q.1.val,q.2)

def orderedCenteredOuterOnlyPad {r R : ℕ} (h : r<R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedCenteredOuterSite r R)) :
    OrderedRationalRodArray (OrderedCenteredOutsideGlobal r) :=
  fun z=>if hz : ∃ x,orderedCenteredSplitPhysical h (.inr x)=z.1.val then X (hz.choose,z.2) else pad

theorem orderedCenteredOutsideRational_pad {r R : ℕ} (h : r<R) (pad : Bool)
    (X : OrderedRationalRodArray (OrderedCenteredSplitSite r R)) :
    orderedCenteredOutsideRational r (orderedCenteredRationalPad h pad X) =
      orderedCenteredOuterOnlyPad h pad (fun q=>X (.inr q.1,q.2)) := by
  funext z
  unfold orderedCenteredOutsideRational orderedCenteredRationalPad orderedCenteredOuterOnlyPad
  by_cases hy : ∃ x,orderedCenteredSplitPhysical h (.inr x)=z.1.val
  · have hx : ∃ x,orderedCenteredSplitPhysical h x=z.1.val := ⟨.inr hy.choose,hy.choose_spec⟩
    rw [dite_eq_left hx,dite_eq_left hy]
    have hc : hx.choose = Sum.inr hy.choose :=
      orderedCenteredSplitPhysical_inj h (hx.choose_spec.trans hy.choose_spec.symm)
    rw [hc]
  · have hx : ¬ ∃ x,orderedCenteredSplitPhysical h x=z.1.val := by
      rintro ⟨x|y,hh⟩
      · exact z.1.property ⟨x,(orderedCenteredDLR_innerPhysical h x).symm.trans hh⟩
      · exact hy ⟨y,hh⟩
    rw [dite_eq_right hx,dite_eq_right hy]

theorem orderedCenteredOuterOnlyPad_measurable {r R : ℕ} (h : r<R) (pad : Bool) :
    Measurable (orderedCenteredOuterOnlyPad h pad) := by
  apply Measurable.of_eval
  intro z
  unfold orderedCenteredOuterOnlyPad
  split_ifs with hz
  · exact measurable_pi_apply _
  · exact measurable_const

end TFIMCKG
