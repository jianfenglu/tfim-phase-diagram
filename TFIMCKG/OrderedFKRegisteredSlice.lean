module
public import TFIMCKG.OrderedFKComparisonLocalLaw
public import TFIMCKG.OrderedFKFixedWireBridge

/-! Assemble the named fixed wire estimate with the actual exterior
quotient, keeping the test transport explicit. No mesh limit or
larger rectangle enters this generic step. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

universe u
variable {V W E F : Type u} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

def orderedRegisteredIndicator (B : (E→Bool)→Prop) (a : E→Bool) : ℝ :=
  if B a then 1 else 0

structure OrderedFKRegisteredSlice
    (s d : F→W) (J : F→ℝ) (s₀ d₀ : E→V) (J₀ : E→ℝ) where
  v : V→W
  e : E↪F
  weight : orderedFKCompareWeight e s d J =
    orderedExteriorDomainWeight v s₀ d₀
      (fun a : orderedFKCompareExterior e=>s a.val)
      (fun a : orderedFKCompareExterior e=>d a.val) J₀
      (fun a : orderedFKCompareExterior e=>J a.val)

theorem orderedFKRegisteredSlice_oneOutside
    (s d : F→W) (J : F→ℝ) (hJ : ∀ f,0≤J f)
    (s₀ d₀ : E→V) (J₀ : E→ℝ) (C : OrderedFKRegisteredSlice s d J s₀ d₀ J₀)
    (B₀ : (E→Bool)→Prop) (δ : ℝ)
    (hWire : OrderedUniformWireUpper s₀ d₀ J₀ (orderedRegisteredIndicator B₀) δ)
    (b : orderedFKCompareExterior C.e→Bool)
    (hMass : 0<finiteSlicePartition (orderedFKCompareWeight C.e s d J) b) :
    finiteSliceMean (orderedFKCompareWeight C.e s d J) (fun p=>if B₀ p.1 then 1 else 0) b≤δ := by
  let E₁ := orderedFKCompareExterior C.e
  let S : E₁→W := fun a=>s a.val
  let D : E₁→W := fun a=>d a.val
  let K : E₁→ℝ := fun a=>J a.val
  let U := orderedExteriorDomainWeight C.v s₀ d₀ S D J₀ K
  let Y := orderedFKCompareWeight C.e s d J
  let F₀ := orderedRegisteredIndicator B₀
  have he : Y=U := C.weight
  have hp : 0<finiteSlicePartition U b := he ▸ hMass
  have hk : ∀ a,0≤K a := fun a=>hJ a.val
  have hr : finiteSliceMean U (fun p=>F₀ p.1) b≤δ :=
    @orderedFKFixedOutside_upper W V E E₁ _ _ _ _ C.v s₀ d₀ S D J₀ K hk b F₀ δ hWire hp
  change finiteSliceMean Y (fun p=>F₀ p.1) b≤δ
  rw [he]
  exact hr

theorem orderedFKRegisteredSlice_conditionalUpper
    (s d : F→W) (J : F→ℝ) (hJ : ∀ f,0≤J f)
    (s₀ d₀ : E→V) (J₀ : E→ℝ) (C : OrderedFKRegisteredSlice s d J s₀ d₀ J₀)
    (A B : (F→Bool)→Prop) (hA : OrderedFKReadsOn (Set.range C.e)ᶜ A)
    (B₀ : (E→Bool)→Prop) (hB : ∀ a b,B (orderedFKCompareFill C.e a b)↔B₀ a)
    (δ : ℝ) (hMass : 0<orderedMeasuredEventMass (orderedFKNormalizedGeometry s d J) A)
    (hWire : OrderedUniformWireUpper s₀ d₀ J₀ (orderedRegisteredIndicator B₀) δ) :
    orderedMeasuredCondMass (orderedFKNormalizedGeometry s d J) A B≤δ := by
  apply orderedFKCompare_exterior_conditional_le C.e s d J hJ A B hA B₀ hB δ hMass
  intro b _ hb
  exact orderedFKRegisteredSlice_oneOutside s d J hJ s₀ d₀ J₀ C B₀ δ hWire b hb

end TFIMCKG
