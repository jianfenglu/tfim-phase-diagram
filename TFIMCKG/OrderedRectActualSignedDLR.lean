module
public import TFIMCKG.OrderedActualPoissonSignedEnvelope

/-! One actual infinite-volume signed density on physical hard-pin
rectangles supplies the previously separate finite-plus domination. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators NNReal

variable {Ω : Type} [m₀ : MeasurableSpace Ω]

def orderedHardPinRectOuter (n h : ℕ) : OrderedHardPinRectCollar n h→ℤ×ℤ
  | .inl (b,i) => ((i.val:ℤ),if b then (h:ℤ)+2 else 0)
  | .inr (b,j) => (if b then (n:ℤ)+1 else -1,(j.val:ℤ)+1)

def orderedPhysicalSpatialSpin (path : Ω→(ℤ×ℤ)→ℝ→Bool) (x : ℤ×ℤ) (w : Ω) : ℝ :=
  spin (path w x 0)

def orderedPhysicalWorldlineSupport (μ : Measure Ω) (path : Ω→(ℤ×ℤ)→ℝ→Bool) : Prop :=
  ∀ x,∀ᵐ w ∂μ, OrderedFiniteJump (fun t=>spin (path w x t))

/-- Full signed nearest-neighbor density at the literal rectangle.
There is no plus-boundary comparison in this thermodynamic interface. -/
structure OrderedRectActualSignedDLRSpec
    (μ : Measure Ω) (path : Ω→(ℤ×ℤ)→ℝ→Bool) (K : ℝ) (g : ℝ≥0) where
  outside : ℕ→ℕ→MeasurableSpace Ω
  sub : ∀ n h,outside n h≤m₀
  supported : orderedPhysicalWorldlineSupport μ path
  signed : ∀ n h (x : OrderedRectSite n h),
    OrderedNearestNeighborWorldlineDLR (m₀:=m₀) μ (outside n (h+1))
      (orderedUniformPoissonWorldline (OrderedRectSite n h) g) orderedPoissonWorldlinePath
      orderedRectBondSrc orderedRectBondDst (orderedHardPinRectCollarSite n h) K
      (fun w j t=>path w (orderedHardPinRectOuter n h j) t)
      (orderedPhysicalSpatialSpin path (orderedRectPinPhysicalSite n (h+1) (orderedPinRectVertices n h (.inl x))))
      (fun w=>spin (orderedPoissonWorldlinePath w x 0))

def orderedRectPlusDLR_of_actualSigned
    (μ : Measure Ω) (path : Ω→(ℤ×ℤ)→ℝ→Bool) (K : ℝ) (hK : 0≤K)
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (D : OrderedRectActualSignedDLRSpec μ path K g) :
    OrderedRectPlusDLR μ (orderedPhysicalSpatialSpin path) K (g:ℝ) where
  outside := D.outside
  sub := D.sub
  finite_plus_dominates := by
    intro n t z hz
    cases t with
    | zero =>
      have H := hz
      change 0≤(orderedRectPinPhysicalSite n 0 z).1 ∧
        (orderedRectPinPhysicalSite n 0 z).1≤n ∧
        1≤(orderedRectPinPhysicalSite n 0 z).2 ∧
        (orderedRectPinPhysicalSite n 0 z).2≤0 at H
      omega
    | succ h =>
      obtain ⟨a,rfl⟩ := (orderedPinRectVertices n h).surjective z
      rcases a with x|y
      · let A := OrderedRectSite n h
        let Ext := fun w j t=>path w (orderedHardPinRectOuter n h j) t
        let F := fun w : OrderedPoissonWorldlineSample A=>spin (orderedPoissonWorldlinePath w x 0)
        have hE : ∀ᵐ w ∂μ,∀ j,OrderedFiniteJump (fun t=>spin (Ext w j t)) :=
          eventually_all.mpr (fun j=>D.supported (orderedHardPinRectOuter n h j))
        have hI (M : ℕ) (a b : SpinConfig (GraphFKVertex A M)) (H : disorderedSpinOrdered a b) :
            spin (a (x,0))≤spin (b (x,0)) := by
          have h := H (x,0)
          cases ha : a (x,0) <;> cases hb : b (x,0) <;> simp_all [spin]
        have h := orderedActualPoissonSigned_envelopes (m₀:=m₀) μ (D.outside n (h+1)) g hg
          orderedRectBondSrc orderedRectBondDst (orderedHardPinRectCollarSite n h) K hK Ext _ _ F
          (orderedPoissonPhysicalSpinRiemann _ x) hI hE (D.signed n h x)
        have hp := orderedPoisson_fullHardPinRectKernel
          (orderedUniformPoissonRate A g) (orderedUniformPoissonTag A)
          (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g) hg K x
        filter_upwards [h] with w hw
        exact hw.2.trans_eq hp
      · have H := (orderedRectPinPhysicalSite_interior_iff n (h+1)
          (orderedPinRectVertices n h (.inr y))).mp hz
        have hy := (orderedPinRectVertices_plus n h (.inr y)).mpr ⟨y,rfl⟩
        exact False.elim (H (Finset.mem_union.mpr hy))

end TFIMCKG
