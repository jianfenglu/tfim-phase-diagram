module
public import TFIMCKG.OrderedCenteredRealSignedDLR
public import TFIMCKG.OrderedRationalSparseTilt

/-! Registration of both pure-phase signs for the literal full
time-integrated sparse test, without replacing it by a time-zero
test or dropping repeated occurrence labels. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology BigOperators Interval

variable {Ω : Type} [m₀ : MeasurableSpace Ω]

theorem orderedSparseBoxPosition_physical (r j : ℕ) (h : j≤r) :
    orderedCenteredPhysicalSite r (orderedSparseBoxPosition r j)=((j:ℤ),0) := by
  have H : r+j≤2*r := by omega
  apply Prod.ext
  · change ((min (r+j) (2*r):ℕ):ℤ)-(r:ℤ)=(j:ℤ)
    rw [min_eq_left H]
    omega
  · change (r:ℤ)-(r:ℤ)=0
    exact sub_self _

theorem orderedSparseCenteredPositions_eventually (k : ℕ) (P : Fin k→ℕ) :
    ∀ᶠ r in atTop,∀ j, P j≤r := by
  apply eventually_all.mpr
  intro j
  exact eventually_ge_atTop (P j)

theorem orderedCenteredSparseSignedDLR_of_rational
    (r : ℕ) (g : ℝ≥0) (K : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hmeas : ∀ x (t : OrderedUnitWorldlineTime), Measurable (fun w=>P w x t.val))
    (hLeft : ∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (P w x))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (t : ℝ) (k : ℕ) (pos : Fin k→ℕ) (hFit : ∀ j,pos j≤r) :
    let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
    let ν := μ.map R
    let T := orderedRationalSparseTilt k (orderedSparseBoxPosition r ∘ pos) t
    let F := T∘orderedCenteredInnerRational r
    let Q := orderedCenteredKernelOnGlobal r g K T
    Integrable F ν → Integrable Q ν →
    MeasureTheory.condExp (orderedCenteredOutsideSigma r) ν F =ᵐ[ν] Q →
    OrderedNearestNeighborWorldlineDLR (m₀:=m₀) μ (orderedCenteredRealOutside r P)
      (orderedUniformPoissonWorldline (Site (2*r+1)) g)
      orderedPoissonWorldlinePath orderedRectBondSrc orderedRectBondDst
      (criticalExitInner r) K (fun w j s=>P w (orderedSparseCenteredExterior r j) s)
      (orderedSparseColumnTilt (orderedSparsePhysicalColumn P) t k pos)
      (orderedPoissonPhysicalSparseTilt k (orderedSparseBoxPosition r ∘ pos) t) := by
  dsimp only
  intro hF hQ hEq
  let loc : Fin k→Site (2*r+1) := orderedSparseBoxPosition r ∘ pos
  let T := orderedRationalSparseTilt k loc t
  have hCollar : ∀ᵐ w ∂μ,∀ j : CriticalSquareExit r,
      OrderedFiniteJump (fun s=>spin (P w (orderedSparseCenteredExterior r j) s)) :=
    eventually_all.mpr (fun j=>hSupport (orderedSparseCenteredExterior r j))
  have hc := orderedCenteredRealSignedDLR_of_rational r g K μ P hmeas hLeft hCollar
    T (orderedRationalSparseTilt_measurable k loc t) hF hQ hEq
  have href : (fun a : OrderedPoissonWorldlineSample (Site (2*r+1)) =>
      T (orderedWorldlineRationalRead (orderedPoissonWorldlinePath a))) =
      orderedPoissonPhysicalSparseTilt k loc t := by
    funext a
    exact orderedRationalSparseTilt_read k loc t (orderedPoissonWorldlinePath a)
      (fun j=>orderedPoissonWorldline_spin_finiteJump a (loc j))
  have hG : ∀ᵐ w ∂μ,∀ j : Fin k,
      OrderedFiniteJump (fun s=>spin (P w (orderedCenteredPhysicalSite r (loc j)) s)) :=
    eventually_all.mpr (fun j=>hSupport (orderedCenteredPhysicalSite r (loc j)))
  have hObs :
      (fun w=>T (orderedWorldlineRationalRead (fun x s=>P w (orderedCenteredPhysicalSite r x) s)))
        =ᵐ[μ] orderedSparseColumnTilt (orderedSparsePhysicalColumn P) t k pos := by
    filter_upwards [hG] with w hw
    change T (orderedWorldlineRationalRead (fun x s=>P w (orderedCenteredPhysicalSite r x) s)) = _
    unfold T
    rw [orderedRationalSparseTilt_read k loc t
      (fun x s=>P w (orderedCenteredPhysicalSite r x) s) hw]
    unfold orderedSparseColumnTilt orderedSparsePhysicalColumn
    congr 2
    exact Finset.sum_congr rfl (fun j _=>by
      change (∫s in (0:ℝ)..1,spin (P w (orderedCenteredPhysicalSite r
        (orderedSparseBoxPosition r (pos j))) s)) = _
      rw [orderedSparseBoxPosition_physical r (pos j) (hFit j)])
  unfold OrderedNearestNeighborWorldlineDLR at hc ⊢
  rw [href] at hc
  exact (condExp_congr_ae hObs.symm).trans hc

end TFIMCKG
