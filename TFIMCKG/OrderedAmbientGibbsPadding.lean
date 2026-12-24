module
public import TFIMCKG.OrderedPhysicalGibbsTagEquivariance
public import TFIMCKG.OrderedCenteredActualFiniteDLR
public import TFIMCKG.OrderedHardRectActualFiniteDLR

/-! Canonical common marked finite law and rational padding across
both actual split charts. Thermodynamic limits can now use the same
ambient laws regardless of which inner test box is selected. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal BigOperators

def orderedAmbientBoxWallAnchor (R : ℕ) (w : OrderedBoxWall) :
    orderedBoxWallLabel R w→Site (2*R+1) := by
  cases w with
  | free => exact Empty.elim
  | pin b => exact criticalExitInner R

def orderedAmbientRationalPad (R : ℕ) (pad : Bool)
    (X : OrderedRationalRodArray (Site (2*R+1))) : OrderedGlobalRationalPath :=
  fun z=>if hz : ∃ x,orderedCenteredPhysicalSite R x=z.1 then X (hz.choose,z.2) else pad

def orderedAmbientRationalReadout (R : ℕ) (pad : Bool)
    (w : OrderedPoissonWorldlineSample (Site (2*R+1))) : OrderedGlobalRationalPath :=
  orderedAmbientRationalPad R pad (orderedWorldlineRationalRead (orderedPoissonWorldlinePath w))

theorem orderedAmbientRationalPad_measurable (R : ℕ) (pad : Bool) :
    Measurable (orderedAmbientRationalPad R pad) := by
  apply Measurable.of_eval
  intro z
  unfold orderedAmbientRationalPad
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem orderedAmbientRationalReadout_measurable (R : ℕ) (pad : Bool) :
    Measurable (orderedAmbientRationalReadout R pad) :=
  (orderedAmbientRationalPad_measurable R pad).comp
    (Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable z.1 (z.2.val:ℝ)))

def orderedAmbientMarkedGibbs (R : ℕ) (wall : OrderedBoxWall) (g : ℝ≥0) (K : ℝ) :
    Measure (OrderedPoissonWorldlineSample (Site (2*R+1))) :=
  orderedNormalizedGibbsWeight (orderedUniformPoissonWorldline (Site (2*R+1)) g)
    (fun w=>orderedWorldlineSignedEnergy (orderedRectBondSrc (n:=2*R) (h:=2*R)) orderedRectBondDst
      (orderedAmbientBoxWallAnchor R wall) K (orderedPoissonWorldlinePath w)
      (orderedBoxWallFixedPath R wall))

def orderedAmbientRationalGibbs (R : ℕ) (wall : OrderedBoxWall) (g : ℝ≥0) (K : ℝ) (pad : Bool) :
    Measure OrderedGlobalRationalPath :=
  (orderedAmbientMarkedGibbs R wall g K).map (orderedAmbientRationalReadout R pad)

section Generic
variable {A E : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype E]

def orderedAmbientChartReadout {R : ℕ} (e : A≃Site (2*R+1)) (pad : Bool)
    (w : OrderedPoissonWorldlineSample A) : OrderedGlobalRationalPath :=
  fun z=>if hz : ∃ x,orderedCenteredPhysicalSite R (e x)=z.1 then
    orderedPoissonWorldlinePath w hz.choose (z.2.val:ℝ) else pad

theorem orderedAmbientChartReadout_eq {R : ℕ} (e : A≃Site (2*R+1)) (pad : Bool)
    (w : OrderedPoissonWorldlineSample A) :
    orderedAmbientChartReadout e pad w =
      orderedAmbientRationalReadout R pad (orderedWorldlineSampleRelabel e w) := by
  funext z
  unfold orderedAmbientChartReadout orderedAmbientRationalReadout orderedAmbientRationalPad
  by_cases hd : ∃ x,orderedCenteredPhysicalSite R (e x)=z.1
  · have hc : ∃ x,orderedCenteredPhysicalSite R x=z.1 := ⟨e hd.choose,hd.choose_spec⟩
    rw [dite_eq_left hd,dite_eq_left hc]
    rw [show hc.choose=e hd.choose from orderedCenteredPhysicalSite_inj R
      (hc.choose_spec.trans hd.choose_spec.symm)]
    exact (orderedWorldlineRelabel_path e w hd.choose (z.2.val:ℝ)).symm
  · have hc : ¬ ∃ x,orderedCenteredPhysicalSite R x=z.1 := by
      rintro ⟨y,hy⟩
      exact hd ⟨e.symm y,by simpa only [Equiv.apply_symm_apply] using hy⟩
    rw [dite_eq_right hd,dite_eq_right hc]

theorem orderedAmbientGibbs_via_chart {R : ℕ} (e : A≃Site (2*R+1))
    (eb : E≃OrderedRectBond (2*R) (2*R)) (s d : E→A)
    (h : orderedIncidenceIso e eb s d orderedRectBondSrc orderedRectBondDst)
    (wall : OrderedBoxWall) (ell : orderedBoxWallLabel R wall→A)
    (he : ∀ j,e (ell j)=orderedAmbientBoxWallAnchor R wall j)
    (g : ℝ≥0) (K : ℝ) (pad : Bool) :
    (orderedNormalizedGibbsWeight (orderedUniformPoissonWorldline A g)
      (fun w=>orderedWorldlineSignedEnergy s d ell K (orderedPoissonWorldlinePath w)
        (orderedBoxWallFixedPath R wall))).map (orderedAmbientChartReadout e pad) =
      orderedAmbientRationalGibbs R wall g K pad := by
  have hM := orderedPhysicalGibbsLaw_relabel e eb s d orderedRectBondSrc orderedRectBondDst h
    ell (orderedAmbientBoxWallAnchor R wall) he K g (orderedBoxWallFixedPath R wall)
    (orderedBoxWallFixedPath_finiteJump R wall)
  have hRead : orderedAmbientChartReadout e pad =
      orderedAmbientRationalReadout R pad∘orderedWorldlineSampleRelabel e :=
    funext (orderedAmbientChartReadout_eq e pad)
  rw [hRead,←Measure.map_map (orderedAmbientRationalReadout_measurable R pad)
    (orderedWorldlineSampleRelabel_measurable e),hM]
  rfl

end Generic

theorem orderedCenteredFiniteGibbs_eq_ambient {r R : ℕ} (fit : r<R)
    (wall : OrderedBoxWall) (g : ℝ≥0) (K : ℝ) (pad : Bool)
    [MeasurableSingletonClass (OrderedCenteredSplitSite r R)] :
    orderedCenteredFiniteGibbs fit wall g K pad=orderedAmbientRationalGibbs R wall g K pad := by
  apply orderedAmbientGibbs_via_chart (orderedCenteredDLRVertexEquiv fit) (orderedCenteredDLREdgeEquiv fit)
    _ _ (orderedCenteredDLR_incidence fit) wall (Sum.inr∘orderedCenteredDLRWallAnchor wall fit)
  cases wall with
  | free => intro j; exact Empty.elim j
  | pin b => intro j; rfl

theorem orderedHardRectFiniteGibbs_eq_ambient {n h R : ℕ} (fit : OrderedHardRectFits n h R)
    (wall : OrderedBoxWall) (g : ℝ≥0) (K : ℝ) (pad : Bool)
    [MeasurableSingletonClass (OrderedHardRectSplitSite n h R)] :
    orderedHardRectFiniteGibbs fit wall g K pad=orderedAmbientRationalGibbs R wall g K pad := by
  apply orderedAmbientGibbs_via_chart (orderedHardRectDLRVertexEquiv fit) (orderedHardRectDLREdgeEquiv fit)
    _ _ (orderedHardRectDLR_incidence fit) wall (Sum.inr∘orderedHardRectDLRWallAnchor wall fit)
  cases wall with
  | free => intro j; exact Empty.elim j
  | pin b => intro j; rfl

end TFIMCKG
