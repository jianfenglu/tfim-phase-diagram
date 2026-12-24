module
public import TFIMCKG.OrderedAnnulusGoodFaceAmbient
public import TFIMCKG.OrderedAnnulusFrontierCard

/-! A successful exterior rectangle does not merely produce a
crossing somewhere: its specified old-frontier rod is clear and
belongs to an active label at the actual source radius. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {N H M : ℕ} {E V : Type*}

theorem orderedAnnulusGoodFace_active
    (c : ℕ × ℕ) (j n : ℕ) (hjn : j<n)
    (s d : E → V)
    (v : GraphFKVertex V M ↪ OrderedAnnulusRectVertex N H M)
    (e : GraphFKEdge V E M ↪ OrderedAnnulusRectEdge N H M)
    (hI : ∀ a, v (graphFKSrc s a)=graphFKSrc orderedRectBondSrc (e a) ∧
      v (graphFKDst d a)=graphFKDst orderedRectBondDst (e a))
    (hR : ∀ z, j ≤ orderedAnnulusSiteRadius c (v z).1)
    (hRod : ∀ x t, e (.inr (x,t))=.inr ((v (x,0)).1,t))
    (A B : V → Prop)
    (hA : ∀ x, A x → orderedAnnulusNoncorner c j (v (x,0)).1)
    (hB : ∀ y : GraphFKVertex V M, B y.1 → n ≤ orderedAnnulusSiteRadius c (v y).1)
    (a : OrderedAnnulusRectEdge N H M → Bool)
    (hSuccess : orderedMeshFaceArmAsCross s d A B (a ∘ e)) :
    ∃ x : V, A x ∧
      (∀ t, a (.inr ((v (x,0)).1,t))=true) ∧
      ∃ z : OrderedAnnulusRectVertex N H M,
        orderedAnnulusSiteRadius c z.1=n ∧
        fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
          (orderedAnnulusRegionMask (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
            (fun u => j≤orderedAnnulusSiteRadius c u.1) a) (v (x,0)) z := by
  rw [orderedMeshFaceArmAsCross_iff_seam] at hSuccess
  obtain ⟨x,hx,hClear,y,hy,hPath⟩ := hSuccess
  let S := graphFKSrc (M:=M) (@orderedRectBondSrc N H)
  let D := graphFKDst (M:=M) (@orderedRectBondDst N H)
  let R := fun u : OrderedAnnulusRectVertex N H M => j≤orderedAnnulusSiteRadius c u.1
  let w := orderedAnnulusRegionMask S D R a
  have lift (x y : GraphFKVertex V M)
      (h : fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) (a ∘ e) x y) :
      fkIntrinsicConnected S D w (v x) (v y) := by
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | rel x y h =>
      obtain ⟨b,hb,rfl,rfl⟩ := h
      obtain ⟨hs,hd⟩ := hI b
      have hopen : w (e b)=true := by
        have hS : R (S (e b)) := by
          change R (graphFKSrc orderedRectBondSrc (e b))
          rw [← hs]
          exact hR _
        have hD : R (D (e b)) := by
          change R (graphFKDst orderedRectBondDst (e b))
          rw [← hd]
          exact hR _
        simp only [w,orderedAnnulusRegionMask,hS,hD,true_and,decide_true,Bool.and_true]
        exact hb
      exact Relation.EqvGen.rel _ _ ⟨e b,hopen,hs.symm,hd.symm⟩
    | symm x y h ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hPath' := lift _ _ hPath
  have hRadius : orderedAnnulusSiteRadius c (v (x,0)).1=j :=
    orderedAnnulusFrontierSites_radius (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA x hx⟩)
  have hAdj (b : OrderedAnnulusRectEdge N H M) :
      orderedAnnulusSiteRadius c (S b).1 ≤ orderedAnnulusSiteRadius c (D b).1+1 ∧
      orderedAnnulusSiteRadius c (D b).1 ≤ orderedAnnulusSiteRadius c (S b).1+1 :=
    orderedAnnulusRadius_meshEdge c b
  obtain ⟨f,u,z,hf,hu,hz,hi,hSeg⟩ := orderedAnnulusIntrinsic_first_radius_crossing S D
    (fun u => orderedAnnulusSiteRadius c u.1) hAdj n w (hB y hy) (hRadius ▸ hjn) hPath'.symm
  refine ⟨x,hx,?_,u,hu,?_⟩
  · intro t
    have hh := hClear t
    change a (e (.inr (x,t)))=true at hh
    exact hRod x t ▸ hh
  · exact Relation.EqvGen.trans _ _ _ hPath'
      (fkIntrinsicConnected_mono (orderedAnnulusRegionMask_le S D _ w) hSeg)

end TFIMCKG
