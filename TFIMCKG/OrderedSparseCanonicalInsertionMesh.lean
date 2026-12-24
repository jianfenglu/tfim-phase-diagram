module
public import TFIMCKG.OrderedPhysicalSparseSpinObservation

/-! Identify the canonical sparse transverse Ising raw moment with the
mesh physical test. Injectivity is required exactly because the paper's
canonical line assigns a field once per occupied site. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal Topology Interval BigOperators

def orderedSparseFittedLineIndex (R k : ℕ) (pos : Fin k→ℕ) (hFit : ∀ j,pos j≤R)
    (j : Fin k) : Fin (2*R+1) := ⟨R+pos j,by have hj := hFit j; omega⟩

theorem orderedSparseCanonicalField_sum
    (R k : ℕ) (pos : Fin k→ℕ) (hFit : ∀ j,pos j≤R) (hi : Function.Injective pos)
    (t : ℝ) (F : Fin (2*R+1)→ℝ) :
    (∑ x,orderedSparseCanonicalLineField R k pos t x*F x)=
    ∑ j,t*F (orderedSparseFittedLineIndex R k pos hFit j) := by
  classical
  let ix := orderedSparseFittedLineIndex R k pos hFit
  have hix : Function.Injective ix := by
    intro i j e
    apply hi
    have h := congrArg Fin.val e
    change R+pos i=R+pos j at h
    omega
  have hMem (x : Fin (2*R+1)) :
      x ∈ Finset.univ.image ix ↔ ∃ j : Fin k,x.val=R+pos j := by
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨j,rfl⟩
    · rintro ⟨j,hj⟩
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Fin.ext hj.symm⟩
  calc
    _ = ∑ x, if x∈Finset.univ.image ix then t*F x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x∈Finset.univ.image ix
      · simp [orderedSparseCanonicalLineField,hx,(hMem x).mp hx]
      · have he : ¬∃ j : Fin k, x.val=R+pos j := fun h => hx ((hMem x).mpr h)
        simp [orderedSparseCanonicalLineField,hx,he]
    _ = ∑ x ∈ Finset.univ.image ix, t*F x := by
      rw [←Finset.sum_filter]
      congr 1
      ext x
      simp
    _ = _ := Finset.sum_image (fun _ _ _ _ e=>hix e)

theorem orderedSparseCanonicalField_line_site
    (R k : ℕ) (pos : Fin k→ℕ) (hFit : ∀ j,pos j≤R) (j : Fin k) :
    orderedCanonicalLine R (orderedSparseFittedLineIndex R k pos hFit j)=
      orderedSparseBoxPosition R (pos j) := by
  have hh := hFit j
  apply Prod.ext
  · apply Fin.ext
    exact (min_eq_left (show R+pos j≤2*R by omega)).symm
  · rfl

theorem orderedSparseRawMeshMoment_base_as_Ising
    {V E H : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype H]
    (M : ℕ) (s d : E→V) (h : H→V)
    (J : E→ℝ) (B D : H→ℝ) (g : ℝ) (x : V) (b : Bool) :
    orderedSparseRawMeshMoment M s d h J B D g x b =
    disorderedIsingMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (orderedMeshSiteField M h B) (fun a=>
        (if b then spin (a (x,0)) else 1) *
          Real.exp (∑ p : H×Fin (M+1),D p.1/((M:ℝ)+1)*spin (a (h p.1,p.2)))) := by
  let src := ghostTrotterSrc (n:=M) s h
  let dst := ghostTrotterDst (H:=H) (n:=M) d
  let shift : GhostTrotterEdge V E H M→ℝ :=
    Sum.elim (fun _=>0) (fun p=>D p.1/((M:ℝ)+1))
  let F (a : SpinConfig (GraphFKVertex V M)) :=
    (if b then spin (a (x,0)) else 1) *
      Real.exp (∑ p : H×Fin (M+1),D p.1/((M:ℝ)+1)*spin (a (h p.1,p.2)))
  have hTest (σ : GhostTrotterVertex V M→Bool) (hσ : σ (.inr ())=true) :
      (if b then spin (σ (.inl (x,0))) else 1)*orderedSpinFieldTilt src dst shift σ=
        F (σ ∘ Sum.inl) := by
    unfold F orderedSpinFieldTilt
    rw [Fintype.sum_sum_type]
    simp only [src,dst,shift,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,Finset.sum_const_zero,
      zero_add,ghostTrotterSrc,ghostTrotterDst,hσ,show spin true=1 by rfl,mul_one,Function.comp_apply]
  unfold orderedSparseRawMeshMoment
  change orderedGhostPinnedSpinAverage src dst _ (.inr ())
    (fun σ=>(if b then spin (σ (.inl (x,0))) else 1)*orderedSpinFieldTilt src dst shift σ)=_
  rw [←orderedGhostPinnedAverage_as_Ising M s d h J B g F]
  unfold orderedGhostPinnedSpinAverage
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hs : σ (.inr ())=true
  · rw [if_pos hs,if_pos hs]
    exact congrArg (fun y=>y*fkSpinWeight src dst (ghostTrotterStrength M J g B) σ)
      (hTest σ hs)
  · rw [if_neg hs,if_neg hs]

theorem orderedSparseCanonicalField_mesh_sum
    (R k M : ℕ) (pos : Fin k→ℕ) (hFit : ∀ j,pos j≤R) (hi : Function.Injective pos)
    (t : ℝ) (a : SpinConfig (GraphFKVertex (Site (2*R+1)) M)) :
    (∑ p : Fin (2*R+1)×Fin (M+1),
      orderedSparseCanonicalLineField R k pos t p.1/((M:ℝ)+1) *
        spin (a (orderedCanonicalLine R p.1,p.2))) =
      t/((M:ℝ)+1)*(∑ j : Fin k,∑ i : Fin (M+1),spin (a (orderedSparseBoxPosition R (pos j),i))) := by
  let F (y : Fin (2*R+1)) := (∑ i : Fin (M+1),spin (a (orderedCanonicalLine R y,i)))/((M:ℝ)+1)
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ y,orderedSparseCanonicalLineField R k pos t y*F y := by
      apply Finset.sum_congr rfl
      intro y _
      change (∑ i : Fin (M+1), orderedSparseCanonicalLineField R k pos t y/((M:ℝ)+1) *
        spin (a (orderedCanonicalLine R y,i))) = _
      rw [←Finset.mul_sum]
      unfold F
      ring
    _ = _ := by
      rw [orderedSparseCanonicalField_sum R k pos hFit hi t F,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold F
      rw [orderedSparseCanonicalField_line_site R k pos hFit j]
      ring

def orderedCanonicalSparseRawQuantum (wallPlus : Bool) (R k : ℕ)
    (pos : Fin k→ℕ) (K g t : ℝ) (includeSpin : Bool) : ℝ :=
  if wallPlus then orderedSparseCanonicalQuantumRawPlus R k pos K g t includeSpin
  else orderedSparseCanonicalQuantumRawFree R k pos K g t includeSpin

def orderedCanonicalSparseRawMesh (wallPlus : Bool) (R k M : ℕ)
    (pos : Fin k→ℕ) (K g t : ℝ) (includeSpin : Bool) : ℝ :=
  if wallPlus then orderedSparseCanonicalRawPlus R k M pos K g t includeSpin
  else orderedSparseCanonicalRawFree R k M pos K g t includeSpin

def orderedCanonicalRawWall (wallPlus : Bool) : OrderedBoxWall :=
  if wallPlus then .pin true else .free

theorem orderedSparseCanonicalRawMesh_eq_signedMean
    (wallPlus : Bool) (R k M : ℕ) (pos : Fin k→ℕ) (hFit : ∀ j,pos j≤R)
    (hi : Function.Injective pos) (K g t : ℝ) (b : Bool) :
    orderedCanonicalSparseRawMesh wallPlus R k M pos K g t b =
      orderedSignedWorldlineMeshMean M
        (orderedRectBondSrc (n:=2*R) (h:=2*R)) orderedRectBondDst
        (orderedAmbientBoxWallAnchor R (orderedCanonicalRawWall wallPlus)) K g
        (fun h j=>orderedBoxWallFixedPath R (orderedCanonicalRawWall wallPlus) h (orderedWorldlineStepTime M j))
        (orderedMeshSparseSpinInsertion M b (criticalBoxCenter R) k (orderedSparseBoxPosition R∘pos) t) := by
  let s := orderedRectBondSrc (n:=2*R) (h:=2*R)
  let d := orderedRectBondDst (n:=2*R) (h:=2*R)
  let c := criticalExitInner R
  let loc := orderedCanonicalLine R
  let L := orderedSparseCanonicalLineField R k pos t
  let x := criticalBoxCenter R
  let J := fun (_ : OrderedRectBond (2*R) (2*R))=>K
  let G := orderedMeshSparseSpinInsertion M b x k (orderedSparseBoxPosition R∘pos) t
  cases wallPlus
  · change orderedSparseRawMeshMoment M s d loc J (fun _=>0) L g x b =
      orderedSignedWorldlineMeshMean M s d (Empty.elim : Empty→Site (2*R+1)) K g Empty.elim G
    rw [orderedSparseRawMeshMoment_base_as_Ising]
    unfold orderedSignedWorldlineMeshMean
    have hb₁ : orderedMeshSiteField M loc (fun _=>0)=0 := by
      funext z
      simp [orderedMeshSiteField]
    have hb₂ : orderedSignedWorldlineMeshField M K (Empty.elim : Empty→Site (2*R+1)) Empty.elim=0 := by
      funext z
      simp [orderedSignedWorldlineMeshField]
    rw [hb₁,hb₂]
    apply congrArg (disorderedIsingMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) 0)
    funext a
    dsimp only [G,orderedMeshSparseSpinInsertion,orderedWorldlineMeshSparseTilt,Function.comp_apply]
    rw [orderedSparseCanonicalField_mesh_sum R k M pos hFit hi t a]
  · change orderedSparseRawMeshMoment M s d (Sum.elim loc c) J
        (Sum.elim (fun _=>0) (fun _=>K)) (Sum.elim L (fun _=>0)) g x b =
      orderedSignedWorldlineMeshMean M s d c K g (fun _ _=>true) G
    rw [orderedSparseRawMeshMoment_base_as_Ising]
    unfold orderedSignedWorldlineMeshMean
    rw [orderedWorldlineConstField_eq_ghost,orderedMeshSiteField_sum]
    have hb : orderedMeshSiteField M loc (fun _=>0)=0 := by
      funext z
      simp [orderedMeshSiteField]
    rw [hb,zero_add]
    simp only [show spin true=1 by rfl,mul_one]
    apply congrArg (disorderedIsingMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (orderedMeshSiteField M c (fun _=>K)))
    funext a
    dsimp only [G,orderedMeshSparseSpinInsertion,orderedWorldlineMeshSparseTilt,Function.comp_apply]
    have hS :
        (∑ p : (Fin (2*R+1)⊕CriticalSquareExit R)×Fin (M+1),
          (Sum.elim L (fun _=>0)) p.1/((M:ℝ)+1) *
            spin (a ((Sum.elim loc c) p.1,p.2))) =
        (∑ p : Fin (2*R+1)×Fin (M+1),L p.1/((M:ℝ)+1)*spin (a (loc p.1,p.2))) := by
      rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp
      rw [Fintype.sum_prod_type]
    rw [hS,orderedSparseCanonicalField_mesh_sum R k M pos hFit hi t a]

end TFIMCKG
