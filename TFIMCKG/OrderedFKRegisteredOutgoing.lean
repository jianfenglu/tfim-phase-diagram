module
public import TFIMCKG.OrderedDyadicOutgoingFace
public import TFIMCKG.OrderedAnnulusRotatedSupport
public import TFIMCKG.OrderedFKLocalGeometryStep

/-! Register a genuine outgoing-face crossing in the common
comparison region. The annulus path is not a crossing in an
independent comparison graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedFKRegisteredFace_implies_longFace {V W E F : Type*} [Fintype V] [Fintype E]
    (M : ℕ) (s d : E→V) (S D : F→W)
    (P Q : V→Prop) (v : GraphFKVertex V M→W) (e : GraphFKEdge V E M→F)
    (R : Set W) (rad : W→ℕ) (j : ℕ) (w : F→Bool)
    (hEnds : ∀ f,(v (graphFKSrc s f)=S (e f)∧v (graphFKDst d f)=D (e f))∨
      (v (graphFKSrc s f)=D (e f)∧v (graphFKDst d f)=S (e f)))
    (hIn : ∀ f,S (e f)∈R ∧ D (e f)∈R)
    (hP : ∀ x,P x→ rad (v (x,0))≤j/4) (hQ : ∀ y:GraphFKVertex V M,Q y.1→ 2*j≤rad (v y))
    (hFace : orderedMeshFaceArmAsCross s d P Q (w∘e)) :
    orderedFKRadialLongFace S D rad (orderedAnnulusRegionMask S D (·∈R) w) j := by
  obtain ⟨x,hx,_,y,hy,hPath⟩ := (orderedMeshFaceArmAsCross_iff_seam s d P Q (w∘e)).mp hFace
  refine ⟨v (x,0),v y,hP x hx,hQ y hy,?_⟩
  apply orderedIntrinsicConnected_map_forward_unordered v e (graphFKSrc s) (graphFKDst d)
    S D (w∘e) (orderedAnnulusRegionMask S D (·∈R) w) hEnds _ hPath
  intro f h
  change w (e f)=true at h
  have hf := hIn f
  simp [orderedAnnulusRegionMask,h,hf.1,hf.2]

end TFIMCKG
