module
public import TFIMCKG.DisorderedPinnedMeshTransport
public import TFIMCKG.DisorderedPhysicalResamplingChart
/-! The canonical local geometry supplies every argument needed by
the physically implemented safe-site split. Only the pinned center
estimate and legitimate geometric metric premises are left as inputs. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators Matrix

variable {N M : ℕ}
local notation "X" => (Fin (M+1)→Bool)

def DisorderedPhysicalSafeComparison (bnd : Boundary) (U : Finset (Site N))
    (dist : Site N→Site N→ℕ) (r : ℕ) (T : Finset U) (x : U)
    (hDiag : dist x.1 x.1=0) (hx : x∉T)
    (hNbr : ∀ e∈bonds N bnd,∀ u∈e,∀ v∈e,dist x.1 v≤dist x.1 u+1)
    (hSafe : ∀ z,dist x.1 z≤r+1→z∈U)
    (K g p : ℝ) (mesh : ℕ) : Prop :=
  let P := disorderedLocalFreeSites U dist x r T
  let hSep := disorderedLocalFreeSites_separated bnd U dist x r T hNbr hSafe
  let src (e : DisorderedTouchedInner bnd U P hSep) : P := ⟨_,e.2.1⟩
  let dst (e : DisorderedTouchedInner bnd U P hSep) : P := ⟨_,e.2.2⟩
  let pin (e : DisorderedTouchedPins bnd U P hSep T) := disorderedTouchedIn bnd U P hSep e.1
  let collar (e : DisorderedTouchedCollar bnd U P hSep T) := disorderedTouchedIn bnd U P hSep e.1
  let x₀ : P := ⟨x,(disorderedLocalFreeSites_mem U dist x x r T).2 ⟨by rw [hDiag];omega,hx⟩⟩
  DisorderedPinnedComparison x₀ src dst pin collar K g p mesh

set_option maxHeartbeats 500000 in
theorem disorderedPhysicalSafeResponse
    (bnd : Boundary) (U : Finset (Site N)) (dist : Site N→Site N→ℕ) (r : ℕ)
    (allowed : U→Prop)
    (hDiag : ∀ x : U,dist x.1 x.1=0)
    (hNbr : ∀ x : U,∀ e∈bonds N bnd,∀ u∈e,∀ v∈e,dist x.1 v≤dist x.1 u+1)
    (hSafe : ∀ x : U,allowed x→∀ z,dist x.1 z≤r+1→z∈U)
    (K g p : ℝ) (hg : 0<g) (hp : 0<p) (hp1 : p<1)
    (V₁ V₂ : SpinCutMatrix (SpinOutside U))
    (hCmp : ∀ (T : Finset U) (x : U) (hx : x∉T) (ha : allowed x),
      DisorderedPhysicalSafeComparison bnd U dist r T x (hDiag x) hx (hNbr x) (hSafe x ha) K g p (M+1)) :
    DisorderedGuardedLocalResponse
      (disorderedPhysicalPathFunctional bnd U K g V₁ M-disorderedPhysicalPathFunctional bnd U K g V₂ M)
      (fun x=>disorderedLocalCollar U dist x r) p allowed := by
  intro S x ha hx f hf hs
  let T := S.erase x
  let P := disorderedLocalFreeSites U dist x r T
  let hSep := disorderedLocalFreeSites_separated bnd U dist x r T (hNbr x) (hSafe x ha)
  let D := disorderedLocalCollar U dist x r
  have hXT : x∉T := Finset.notMem_erase x S
  let x₀ : P := ⟨x,(disorderedLocalFreeSites_mem U dist x x r T).2 ⟨by rw [hDiag];omega,hXT⟩⟩
  let src (e : DisorderedTouchedInner bnd U P hSep) : P := ⟨_,e.2.1⟩
  let dst (e : DisorderedTouchedInner bnd U P hSep) : P := ⟨_,e.2.2⟩
  let pin (e : DisorderedTouchedPins bnd U P hSep T) := disorderedTouchedIn bnd U P hSep e.1
  let collar (e : DisorderedTouchedCollar bnd U P hSep T) := disorderedTouchedIn bnd U P hSep e.1
  let pinOut (e : DisorderedTouchedPins bnd U P hSep T) := disorderedTouchedOut bnd U P hSep e.1
  let collarOut (e : DisorderedTouchedCollar bnd U P hSep T) := disorderedTouchedOut bnd U P hSep e.1
  let ledger := disorderedTouchedLedger bnd U P hSep T
  have hPin (e : DisorderedTouchedPins bnd U P hSep T) : (pinOut e).1∈T := e.2
  have hCollar (e : DisorderedTouchedCollar bnd U P hSep T) : (collarOut e).1∈D :=
    (disorderedLocalCross_on_shell bnd U dist x r T (hNbr x) (hSafe x ha) e).2
  have hTP (y : U) (hy : y∈T) : y∉P :=
    fun h=>((disorderedLocalFreeSites_mem U dist x y r T).1 h).2 hy
  have hfS : disorderedSupported (insert x₀.1 T) f := by
    change disorderedSupported (insert x (S.erase x)) f
    rw [Finset.insert_erase hx]
    exact hs
  have hGeom : DisorderedPinnedComparison x₀ src dst pin collar K g p (M+1) :=
    hCmp T x hXT ha
  have hProof := disorderedPinnedComparison_originalMesh x₀ src dst pin collar K g p
    (M+1) M rfl hGeom
  have hStep := disorderedPhysicalGuardedSplit_at_chart (M:=M) bnd U P x₀ T D hTP hSep src dst pin collar
    pinOut collarOut hPin hCollar ledger
    (disorderedTouchedLedger_inner bnd U P hSep T)
    (disorderedTouchedLedger_pin bnd U P hSep T)
    (disorderedTouchedLedger_collar bnd U P hSep T)
    K g p hg hp hp1 V₁ V₂ (fun _ _=>false) f hfS hf
  apply hStep
  intro q d e F hF
  exact hProof (fun j a=>q ⟨_,hPin a⟩ j) (fun j a=>d ⟨_,hCollar a⟩ j)
    (fun j a=>e ⟨_,hCollar a⟩ j) F hF

end TFIMCKG
