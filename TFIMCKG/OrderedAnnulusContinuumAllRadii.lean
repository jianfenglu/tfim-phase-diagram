module
public import TFIMCKG.OrderedAnnulusFiniteWiringLimit
public import TFIMCKG.OrderedAnnulusWireSliceNormalize

/-! Final fixed-volume transfer of a wire-uniform normalized
mesh estimate. The anchors may be any fixed finite induced wiring;
the physical two-arm observable always ignores these extra edges. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

theorem orderedAnnulus_square_wire_continuum_of_mesh (B n : ℕ) (K g ε : ℝ)
    (hK : 0≤K) (hg : 0<g)
    [MeasurableSpace (OrderedRectBond (2*B) (2*B) ⊕ OrderedRectSite (2*B) (2*B))]
    [MeasurableSingletonClass (OrderedRectBond (2*B) (2*B) ⊕ OrderedRectSite (2*B) (2*B))]
    (hMesh : ∀ᶠ M : ℕ in atTop, ∀ (G : Type) [Fintype G]
      (sW dW : G → OVS B M) (JW : G → ℝ), (∀ f,0<JW f) →
      orderedFKWireSliceAverage (Sum.elim (orderedAnnulusSquareS B M) sW)
        (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
        (fun w => if orderedAnnulusSquareFail B M n w then 1 else 0)≤ε)
    {I G : Type} [Fintype I] [Fintype G] (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico 0 1)
    (X : I → CircleGraphQuery (OrderedRectSite (2*B) (2*B)) Q) (l r : G → I) :
    let s := @orderedRectBondSrc (2*B) (2*B)
    let d := @orderedRectBondDst (2*B) (2*B)
    let H := orderedAnnulusSquareMask B n
    let Use := fun u : OrderedRectSite (2*B) (2*B) => orderedAnnulusSiteRadius (B,B) u≤n/2
    let Target := fun u : OrderedRectSite (2*B) (2*B) => orderedAnnulusSiteRadius (B,B) u=n
    orderedFiniteWireCircleRatio s d Q X l r (fun _=>K) (fun _=>hK) g hg.le
      (fun w => if orderedCircleTwoArmFailure s d H Use Target w then 1 else 0)≤ε := by
  intro s d H Use Target
  apply orderedFiniteWireTwoArm_limit_upper s d (fun _=>K) (fun _=>hK)
    (fun _ : G => 1) (fun _ => by norm_num) g hg Q hQ X l r H Use Target ε
  filter_upwards [hMesh] with M hM
  have h := hM G (orderedWireSnap M X ∘ l) (orderedWireSnap M X ∘ r) (fun _ => 1) (fun _ => by norm_num)
  unfold orderedFiniteWireTwoArmSlice orderedFKWireSliceAverage at *
  have hFintype (F F' : Fintype (OES B M → Bool))
      (W P : (OES B M → Bool) × (G → Bool) → ℝ) :
      @finiteSliceMean _ _ F W P (fun _ => true) =
        @finiteSliceMean _ _ F' W P (fun _ => true) := by
    rw [Subsingleton.elim F F']
  refine le_trans ?_ h
  apply le_of_eq
  apply hFintype

end TFIMCKG
