module
public import TFIMCKG.OrderedWorldlineTaggedEquivariance
public import TFIMCKG.OrderedRationalGibbsTransport

/-! The normalized finite signed physical law is invariant under exact
vertex and unoriented edge relabeling, including fixed outer marks.
The transport is on original tagged samples and preserves all times. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal BigOperators Interval

variable {A B E F H : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable [Nonempty A] [Nonempty B] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSingletonClass A] [MeasurableSingletonClass B]
variable [Fintype E] [Fintype F] [Fintype H]

theorem orderedPhysicalAction_relabel
    (ev : A≃B) (ee : E≃F) (s d : E→A) (s' d' : F→B) (hE : orderedIncidenceIso ev ee s d s' d')
    (outer : H→A) (outer' : H→B) (hOut : ∀ j,ev (outer j)=outer' j)
    (K : ℝ) (p : H→ℝ→Bool) (w : OrderedPoissonWorldlineSample A) :
    orderedWorldlineSignedEnergy s' d' outer' K
      (orderedPoissonWorldlinePath (orderedWorldlineSampleRelabel ev w)) p =
    orderedWorldlineSignedEnergy s d outer K (orderedPoissonWorldlinePath w) p := by
  let U := orderedPoissonWorldlinePath w
  let V := orderedPoissonWorldlinePath (orderedWorldlineSampleRelabel ev w)
  have hV (x : A) (q : ℝ) : V (ev x) q=U x q :=
    orderedWorldlineRelabel_path ev w x q
  have hEdges : (∑ e,∫q in (0:ℝ)..1,spin (U (s e) q)*spin (U (d e) q)) =
      ∑ e',∫q in (0:ℝ)..1,spin (V (s' e') q)*spin (V (d' e') q) := by
    apply Fintype.sum_equiv ee
    intro e
    congr 1
    funext q
    rcases hE e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [←h₁,←h₂,hV,hV]
    · rw [←h₂,←h₁,hV,hV,mul_comm]
  have hWall : (∑ j,∫q in (0:ℝ)..1,spin (U (outer j) q)*spin (p j q)) =
      ∑ j,∫q in (0:ℝ)..1,spin (V (outer' j) q)*spin (p j q) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    funext q
    rw [←hOut j,hV]
  change K*((∑ e,∫q in (0:ℝ)..1,spin (V (s' e) q)*spin (V (d' e) q))+
    (∑ j,∫q in (0:ℝ)..1,spin (V (outer' j) q)*spin (p j q))) =
    K*((∑ e,∫q in (0:ℝ)..1,spin (U (s e) q)*spin (U (d e) q))+
    (∑ j,∫q in (0:ℝ)..1,spin (U (outer j) q)*spin (p j q)))
  rw [hEdges,hWall]

theorem orderedPhysicalGibbsLaw_relabel
    (ev : A≃B) (ee : E≃F) (s d : E→A) (s' d' : F→B) (hE : orderedIncidenceIso ev ee s d s' d')
    (outer : H→A) (outer' : H→B) (hOut : ∀ j,ev (outer j)=outer' j)
    (K : ℝ) (g : ℝ≥0) (p : H→ℝ→Bool)
    (hp : ∀ j,OrderedFiniteJump (fun t=>spin (p j t))) :
    (orderedNormalizedGibbsWeight (orderedUniformPoissonWorldline A g)
      (fun w=>orderedWorldlineSignedEnergy s d outer K (orderedPoissonWorldlinePath w) p)).map
      (orderedWorldlineSampleRelabel ev) =
    orderedNormalizedGibbsWeight (orderedUniformPoissonWorldline B g)
      (fun w=>orderedWorldlineSignedEnergy s' d' outer' K (orderedPoissonWorldlinePath w) p) := by
  let f := orderedWorldlineSampleRelabel ev
  let W := fun w : OrderedPoissonWorldlineSample B=>
    orderedWorldlineSignedEnergy s' d' outer' K (orderedPoissonWorldlinePath w) p
  have hW : Measurable W :=
    (Classical.choice (orderedPoissonPhysicalSignedRiemann (orderedUniformPoissonWorldline B g)
      s' d' outer' K p hp)).measEnergy
  have hEq : (fun w : OrderedPoissonWorldlineSample A=>
      orderedWorldlineSignedEnergy s d outer K (orderedPoissonWorldlinePath w) p)=W∘f :=
    funext (fun w=>(orderedPhysicalAction_relabel ev ee s d s' d' hE outer outer' hOut K p w).symm)
  rw [hEq,orderedNormalizedGibbsWeight_map _ f (orderedWorldlineSampleRelabel_measurable ev) W hW]
  rw [show (orderedUniformPoissonWorldline A g).map f=orderedUniformPoissonWorldline B g from
    orderedUniformPoissonWorldline_relabel ev g]

end TFIMCKG
