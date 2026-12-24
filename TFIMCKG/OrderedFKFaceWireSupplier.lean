module
public import TFIMCKG.OrderedFKFaceFiniteExterior
public import TFIMCKG.OrderedDomainWireUniformBound

/-! The literal ordered reference face failure bound purchases the
uniform finite wired estimate needed by the fixed outside bridge. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [Nonempty V]
  [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]

theorem orderedFK_faceWire_bound_of_free
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (P Q : V→Prop) (M : ℕ) (δ : ℝ)
    (hFree : orderedMeshFaceArmFailure s d J g P Q M≤δ) :
    OrderedUniformWireUpper (graphFKSrc (M:=M) s) (graphFKDst (M:=M) d)
      (graphFKCoupling M J g) (orderedMeshFaceFailureIndicator s d P Q) δ := by
  intro G _ S D K hK
  let src := Sum.elim (graphFKSrc (M:=M) s) S
  let dst := Sum.elim (graphFKDst (M:=M) d) D
  let J' := Sum.elim (graphFKCoupling (V:=V) M J g) K
  have hJ' : ∀ e : GraphFKEdge V E M⊕G,0≤J' e := by
    rintro (e|e)
    · exact graphFKCoupling_nonneg M J g hg hJ e
    · exact (hK e).le
  have hMass := orderedFKWireSliceAllOpen_pos src dst J' hJ' hK
  exact (orderedFKFace_failure_le_free s d J hJ g hg P Q M S D K
    (fun e=>(hK e).le) (fun _=>true) hMass).trans hFree

end TFIMCKG
