module
public import TFIMCKG.OrderedAnnulusGoodFaceAmbient
public import TFIMCKG.OrderedAnnulusFrontierCard
public import TFIMCKG.OrderedAnnulusAmbientSuccess
public import TFIMCKG.OrderedAnnulusMeasuredTestIndices

/-! A successful exterior rectangle does not merely produce a
crossing somewhere: its specified old-frontier rod is clear and
belongs to an active label at the actual source radius. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {N H M : ℕ} {E V : Type*}

theorem orderedAnnulusGoodFace_active_unordered
    (c : ℕ × ℕ) (j n : ℕ) (hjn : j<n)
    (s d : E → V)
    (v : GraphFKVertex V M ↪ OrderedAnnulusRectVertex N H M)
    (e : GraphFKEdge V E M ↪ OrderedAnnulusRectEdge N H M)
    (hI : ∀ a, (v (graphFKSrc s a)=graphFKSrc orderedRectBondSrc (e a) ∧
      v (graphFKDst d a)=graphFKDst orderedRectBondDst (e a)) ∨
      (v (graphFKSrc s a)=graphFKDst orderedRectBondDst (e a) ∧
      v (graphFKDst d a)=graphFKSrc orderedRectBondSrc (e a)))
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
    apply orderedIntrinsicConnected_map_forward_unordered v e _ _ S D _ w hI _ h
    intro b hb
    have hSD : R (S (e b)) ∧ R (D (e b)) := by
      rcases hI b with ⟨hs,hd⟩|⟨hs,hd⟩
      · change R (graphFKSrc orderedRectBondSrc (e b)) ∧ R (graphFKDst orderedRectBondDst (e b))
        rw [← hs,← hd]
        exact ⟨hR _,hR _⟩
      · change R (graphFKSrc orderedRectBondSrc (e b)) ∧ R (graphFKDst orderedRectBondDst (e b))
        rw [← hs,← hd]
        exact ⟨hR _,hR _⟩
    simp only [w,orderedAnnulusRegionMask,hSD,and_self,decide_true,Bool.and_true]
    exact hb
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

theorem orderedAnnulusFace_profile_det_unordered {V W E F : Type*}
    (v : V ↪ W) (e : E ↪ F) (s d : E → V) (S D : F → W) (R : W → Prop)
    (hI : ∀ a, (v (s a)=S (e a) ∧ v (d a)=D (e a)) ∨
      (v (s a)=D (e a) ∧ v (d a)=S (e a))) (hR : ∀ u, R (v u))
    (a : F → Bool) :
    orderedAnnulusDecodeProfile S D R (orderedAnnulusRegionalProfile S D R a) ∘ e = a ∘ e := by
  rw [orderedAnnulusDecodeProfile_actual]
  funext b
  have hs : R (S (e b)) ∧ R (D (e b)) := by
    rcases hI b with ⟨hs,hd⟩|⟨hs,hd⟩
    · rw [← hs,← hd]
      exact ⟨hR _,hR _⟩
    · rw [← hs,← hd]
      exact ⟨hR _,hR _⟩
  simp [Function.comp_apply,orderedAnnulusRegionMask,hs]

theorem orderedAnnulusFace_bad_embed_unordered {V W E F : Type*}
    [Fintype V] [Fintype W] [Fintype E] [Fintype F] {M : ℕ}
    (v : GraphFKVertex V M ↪ W) (e : GraphFKEdge V E M ↪ F)
    (s d : E → V) (S D : F → W) (J : E → ℝ) (g : ℝ) (K : F → ℝ)
    (hK : ∀ a, 0 ≤ K a) (hJ : ∀ a, graphFKCoupling (V:=V) M J g a = K (e a))
    (hI : ∀ a, (v (graphFKSrc s a)=S (e a) ∧ v (graphFKDst d a)=D (e a)) ∨
      (v (graphFKSrc s a)=D (e a) ∧ v (graphFKDst d a)=S (e a)))
    (A B : V → Prop) :
    orderedFKWeightedEvent (fkFreeBondMarginal S D K)
      (fun a => ¬ orderedMeshFaceArmAsCross s d A B (a ∘ e)) ≤
    orderedFKWeightedEvent (fkFreeBondMarginal (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g))
      (fun a => ¬ orderedMeshFaceArmAsCross s d A B a) := by
  let P := orderedMeshFaceArmAsCross (M:=M) s d A B
  have h := orderedFKWeightedEvent_embed_closed v e (graphFKSrc s) (graphFKDst d) S D
    (graphFKCoupling M J g) K hK hI hJ P
    (fun _ _ hab => orderedMeshFaceArmAsCross_mono s d A B hab)
  have hPos := fkFreePartition_pos S D K hK
  have hPos' := fkFreePartition_pos (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    (fun a => hJ a ▸ hK (e a))
  change orderedFKWeightedEvent (fkFreeBondMarginal S D K) (fun a => ¬P (a ∘ e)) ≤
    orderedFKWeightedEvent (fkFreeBondMarginal (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)) (fun a => ¬P a)
  rw [orderedFKWeightedEvent_complement _ hPos.ne',orderedFKWeightedEvent_complement _ hPos'.ne']
  exact sub_le_sub_left h _

end TFIMCKG
