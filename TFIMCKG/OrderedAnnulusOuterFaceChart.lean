module
public import TFIMCKG.OrderedAnnulusGoodFaceActive

/-! Fixed-box placement of an outward face rectangle. Choosing
`B ≥ (A+1)n` is independent of the logarithmic bad-profile
exponent D: the only restriction on the window is a≤n−j. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedAnnulusOuterFace_fit (A B n j a left : ℕ)
    (hB : (A+1)*n ≤ B) (hj : j<n) (ha : 0<a)
    (hL : B-j<left) (hR : left+a ≤ B+j) :
    A*(n-j) ≤ left ∧ left+A*(n-j) ≤ 2*B ∧ A*(n-j) ≤ B-j := by
  have hN : n≤B := by nlinarith only [hB, Nat.zero_le (A*n)]
  have hjB : j≤B := by omega
  have hLn : A*(n-j)≤A*n := Nat.mul_le_mul_left A (Nat.sub_le ..)
  have hAn : A*n+n ≤ B := by nlinarith only [hB]
  omega

theorem orderedAnnulusOuterFace_good
    (B n j left a : ℕ) (hj : j<n) (hBn : n≤B)
    (hL : B-j<left) (hR : left+a≤B+j)
    (M : ℕ)
    (ω : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool) :
    let hx : 0+2*B≤2*B := by omega
    let hy : B+j+(B-j)≤2*B := by omega
    let v := orderedRectTranslateMeshSites M hx hy
    let e := orderedRectTranslateMeshBonds M hx hy
    let A := fun x : OrderedRectSite (2*B) (B-j) =>
      x ∈ orderedRectBottomSources (orderedRectFaceInterval left a)
    let T := fun y : OrderedRectSite (2*B) (B-j) =>
      y ∈ orderedRectRowBand (n-j) 0 (2*B+1)
    orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst A T (ω ∘ e) →
      ∃ x : OrderedRectSite (2*B) (B-j), A x ∧
        (∀ t, ω (.inr ((v (x,0)).1,t))=true) ∧
        ∃ z : OrderedAnnulusRectVertex (2*B) (2*B) M,
          orderedAnnulusSiteRadius (B,B) z.1=n ∧
          fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
            (orderedAnnulusRegionMask (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
              (fun u => j≤orderedAnnulusSiteRadius (B,B) u.1) ω) (v (x,0)) z := by
  let hx : 0+2*B≤2*B := by omega
  let hy : B+j+(B-j)≤2*B := by omega
  dsimp only
  apply orderedAnnulusGoodFace_active (c:=(B,B)) (j:=j) (n:=n) hj
  · exact orderedRectTranslateMesh_incidence M hx hy
  · intro u
    unfold orderedAnnulusSiteRadius
    change j ≤ max _ (max ((B+j+u.1.2.val)-B) (B-(B+j+u.1.2.val)))
    omega
  · intro x t
    rfl
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hi' := (Finset.mem_filter.mp hi).2
    let x := orderedRectFaceBottom (n:=2*B) (h:=B-j) i
    have hr : x.2.val=0 := rfl
    have hx : x.1.val=i.val := rfl
    unfold orderedAnnulusNoncorner
    change _ ∨ (max ((B+j+x.2.val)-B) (B-(B+j+x.2.val)) = j ∧
      max ((0+x.1.val)-B) (B-(0+x.1.val)) < j)
    exact Or.inr ⟨by omega,by omega⟩
  · intro y hy
    have ht := (Finset.mem_filter.mp hy).2.1
    unfold orderedAnnulusSiteRadius
    change n ≤ max _ (max ((B+j+y.1.2.val)-B) (B-(B+j+y.1.2.val)))
    omega

end TFIMCKG
