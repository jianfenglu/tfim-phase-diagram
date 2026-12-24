module
public import TFIMCKG.OrderedDyadicOpenFaceGeometry

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedDyadicOpenRegisteredSlice {L : ℕ} (A s M : ℕ)
    (x : Site L) (h : OrderedOpenCenterFits x (orderedDyadicFaceDepth A s)) (K g : ℝ) :
    OrderedFKRegisteredSlice (@fkTrotterSrc L M .free) fkTrotterDst (fkTrotterCoupling K g)
      (orderedDyadicRefSrc A s M) (orderedDyadicRefDst A s M) (orderedDyadicRefJ A s M K g) where
  v := orderedDyadicOpenV A s M x h
  e := orderedDyadicOpenE A s M x h
  weight := by
    let e := orderedDyadicOpenE A s M x h
    let v := orderedDyadicOpenV A s M x h
    let J := fkTrotterCoupling (L:=L) (M:=M) (b:=.free) K g
    rw [orderedFKCompareWeight_of_chart e v fkTrotterSrc fkTrotterDst _ _ J
      (orderedDyadicOpen_incidence A s M x h)]
    unfold orderedExteriorDomainWeight
    congr 1
    funext b
    rcases b with b|b
    · exact orderedDyadicOpen_coupling A s M x h K g b
    · rfl

theorem orderedDyadicOpenEdge_supported {L : ℕ} (A s M : ℕ)
    (x : Site L) (h : OrderedOpenCenterFits x (orderedDyadicFaceDepth A s)) (R : Set (FKTrotterVertex L M))
    (hFit : ∀ z,orderedTrotterSupMetric .free (x,(0 : Fin (M+1))) z≤orderedDyadicFaceDepth A s→ z∈R) :
    Set.range (orderedDyadicOpenE A s M x h)⊆orderedFKRegionBonds fkTrotterSrc fkTrotterDst R := by
  rintro _ ⟨f,rfl⟩
  let v := orderedDyadicOpenV A s M x h
  have hV (u : OrderedDyadicRefVertex A s M) : v u∈R := by
    apply hFit
    apply (orderedOpenCenter_chart_range h M (0 : Fin (M+1)) (v u)).mp
    exact ⟨orderedDyadicFaceToSquareV A s M u,rfl⟩
  rcases orderedDyadicOpen_incidence A s M x h f with ⟨hs,hd⟩|⟨hs,hd⟩
  · exact ⟨(show v (orderedDyadicRefSrc A s M f)=fkTrotterSrc (orderedDyadicOpenE A s M x h f) from hs) ▸ hV _,
      (show v (orderedDyadicRefDst A s M f)=fkTrotterDst (orderedDyadicOpenE A s M x h f) from hd) ▸ hV _⟩
  · exact ⟨(show v (orderedDyadicRefDst A s M f)=fkTrotterSrc (orderedDyadicOpenE A s M x h f) from hd) ▸ hV _,
      (show v (orderedDyadicRefSrc A s M f)=fkTrotterDst (orderedDyadicOpenE A s M x h f) from hs) ▸ hV _⟩

end TFIMCKG
