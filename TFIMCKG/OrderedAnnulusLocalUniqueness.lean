module
public import TFIMCKG.OrderedAnnulusUniformCollar
public import TFIMCKG.OrderedAnnulusContinuumAllRadii
public import TFIMCKG.OrderedAnnulusPolynomialBill

/-! Local uniqueness for the physical continuum random-cluster annulus
with each fixed finite set of induced wire anchors, from the collared
pinning lower bound and the canonical line-response integral. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval
set_option maxHeartbeats 1000000

theorem orderedAnnulus_local_uniqueness_finite_anchors
    (r : ℕ) (K g u m : ℝ) (hu : 0≤u) (huK : u<K) (hg : 0<g) (hm : 0<m)
    (hmag : ∀ n h : ℕ, ∀ k ∈ Set.Icc u K, ∀ x (i : ℕ), i≤h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..K, orderedCanonicalLineResponse r K g t) ≤ (2*m^2*(K-u))/8) :
    ∃ A : ℕ, 1≤A ∧ ∀ p : ℕ, ∃ C₀ : ℝ, 0<C₀ ∧
      ∀ᶠ n : ℕ in atTop,
      let B := (A+1)*n
      ∀ [MeasurableSpace (OrderedRectBond (2*B) (2*B) ⊕ OrderedRectSite (2*B) (2*B))]
        [MeasurableSingletonClass (OrderedRectBond (2*B) (2*B) ⊕ OrderedRectSite (2*B) (2*B))],
      ∀ {I G : Type} [Fintype I] [Fintype G] (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
        (X : I → CircleGraphQuery (OrderedRectSite (2*B) (2*B)) Q) (l t : G → I),
      let s := @orderedRectBondSrc (2*B) (2*B)
      let d := @orderedRectBondDst (2*B) (2*B)
      let H := orderedAnnulusSquareMask B n
      let U := fun u : OrderedRectSite (2*B) (2*B) => orderedAnnulusSiteRadius (B,B) u≤n/2
      let T := fun u : OrderedRectSite (2*B) (2*B) => orderedAnnulusSiteRadius (B,B) u=n
      orderedFiniteWireCircleRatio s d Q X l t (fun _=>K) (fun _=>hu.trans huK.le) g hg.le
        (fun q => if orderedCircleTwoArmFailure s d H U T q then 1 else 0)≤C₀/(n:ℝ)^p := by
  obtain ⟨A,c,C,hA,hc,hC,hSupplier⟩ :=
    orderedAnnulus_physical_all_radii_uniform_collar r K g u m hu huK hg hm hmag hI
  refine ⟨A,hA,?_⟩
  intro p
  let D : ℝ := ((p:ℝ)+2)/c
  have hD : 0<D := by unfold D; positivity
  obtain ⟨w,hw,hPhys⟩ := hSupplier D hD
  let k : ℝ := 1/(8*(w:ℝ))
  let C₀ := 8*C+(((2*(p+1)).factorial:ℕ):ℝ)/k^(2*(p+1))*(8*((A:ℝ)+1)+4)*(1+2*g)
  have hC₀ : 0<C₀ := by unfold C₀ k; positivity
  refine ⟨C₀,hC₀,?_⟩
  have hMul : (p:ℝ)+2≤c*D := by
    unfold D
    rw [← mul_div_assoc,mul_comm c,mul_div_cancel_right₀ _ hc.ne']
  filter_upwards [hPhys,eventually_ge_atTop (1:ℕ)] with n hMesh hn
  intro B _ _ I G _ _ Q hQ X l t
  have hNumeric := orderedAnnulus_polynomial_bill p A w n C c D g hw hn hC.le hc.le hg.le hMul
  apply orderedAnnulus_square_wire_continuum_of_mesh B n K g _ (hu.trans huK.le) hg _ Q hQ X l t
  filter_upwards [hMesh] with M hM
  intro G _ sW dW JW hJW
  exact (hM G sW dW JW hJW).trans hNumeric

end TFIMCKG
