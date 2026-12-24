module
public import TFIMCKG.OrderedAnnulusFaceToSeam
public import TFIMCKG.OrderedAnnulusQuarterTurn
public import TFIMCKG.OrderedAnnulusRotatedSupport
public import TFIMCKG.OrderedCollaredStripComparison
public import TFIMCKG.OrderedAnnulusAmbientEmbed

/-! A reflected pair of the same face-arm witness gives a horizontal
same-row reference crossing. Overlap of the two rectangles is allowed:
the two increasing path events are glued by finite FK association. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology
set_option maxHeartbeats 900000

theorem orderedAnnulusMeshSeam_embed {V E V' E' : Type*}
    [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    (M : ℕ) (s d : E → V) (S D : E' → V')
    (J : E → ℝ) (K : E' → ℝ) (g : ℝ) (hg : 0<g) (hK : ∀ e,0≤K e)
    (v : GraphFKVertex V M ↪ GraphFKVertex V' M)
    (f : GraphFKEdge V E M ↪ GraphFKEdge V' E' M)
    (hI : ∀ e, (v (graphFKSrc s e)=graphFKSrc S (f e) ∧ v (graphFKDst d e)=graphFKDst D (f e)) ∨
      (v (graphFKSrc s e)=graphFKDst D (f e) ∧ v (graphFKDst d e)=graphFKSrc S (f e)))
    (hJ : ∀ e, graphFKCoupling M J g e=graphFKCoupling M K g (f e))
    (x y : V) (x' y' : V') (hx : v (x,0)=(x',0)) (hy : v (y,0)=(y',0)) :
    orderedAnnulusMeshSeamRate s d J g x y M≤orderedAnnulusMeshSeamRate S D K g x' y' M := by
  have hK' := graphFKCoupling_nonneg (M:=M) K g hg hK (V:=V')
  let P (a : GraphFKEdge V E M → Bool) := fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) a (x,0) (y,0)
  have h := orderedFKWeightedEvent_embed_closed v f (graphFKSrc s) (graphFKDst d)
    (graphFKSrc S) (graphFKDst D) (graphFKCoupling M J g) (graphFKCoupling M K g)
    hK' hI hJ P (fun _ _ hab => fkIntrinsicConnected_mono hab)
  unfold orderedAnnulusMeshSeamRate
  apply h.trans
  apply orderedFKWeightedEvent_mono _ (fkFreeBondMarginal_nonneg _ _ _ hK')
  intro w hw
  have hh := orderedIntrinsicConnected_map_forward_unordered v f (graphFKSrc s) (graphFKDst d)
    (graphFKSrc S) (graphFKDst D) (w ∘ f) w hI (fun _ hh => hh) hw
  rwa [hx,hy] at hh

theorem orderedAnnulus_meshSeam_mirror_concat (L t : ℕ) (ht : t≤L) (M : ℕ)
    (K g p : ℝ) (hK : 0≤K) (hg : 0<g) (hp : 0≤p)
    (x y : OrderedRectSite L L) (hx : x.2.val=0) (hy : y.2.val=t)
    (h : p≤orderedAnnulusMeshSeamRate (@orderedRectBondSrc L L) (@orderedRectBondDst L L) (fun _ => K) g x y M) :
    let a : OrderedRectSite (3*L) L := (⟨L,by omega⟩,x.1)
    let b : OrderedRectSite (3*L) L := (⟨L+2*t,by omega⟩,x.1)
    p*p≤orderedAnnulusMeshSeamRate (@orderedRectBondSrc (3*L) L) (@orderedRectBondDst (3*L) L)
      (fun _ => K) g a b M := by
  intro a b
  let z : OrderedRectSite (3*L) L := (⟨L+t,by omega⟩,y.1)
  let v₁ := (orderedRectSwapMeshSites L L M).toEmbedding.trans
    (orderedRectTranslateMeshSites (n:=L) (h:=L) (N:=3*L) (H:=L) (x₀:=L) (y₀:=0) M (by omega) (by omega))
  let e₁ := (orderedRectSwapMeshBonds L L M).toEmbedding.trans
    (orderedRectTranslateMeshBonds (n:=L) (h:=L) (N:=3*L) (H:=L) (x₀:=L) (y₀:=0) M (by omega) (by omega))
  let v₂ := (orderedSquareQuarterMeshSites L M).toEmbedding.trans
    (orderedRectTranslateMeshSites (n:=L) (h:=L) (N:=3*L) (H:=L) (x₀:=2*t) (y₀:=0) M (by omega) (by omega))
  let e₂ := (orderedSquareQuarterMeshBonds L M).toEmbedding.trans
    (orderedRectTranslateMeshBonds (n:=L) (h:=L) (N:=3*L) (H:=L) (x₀:=2*t) (y₀:=0) M (by omega) (by omega))
  let src := graphFKSrc (M:=M) (@orderedRectBondSrc L L)
  let dst := graphFKDst (M:=M) (@orderedRectBondDst L L)
  let S := graphFKSrc (M:=M) (@orderedRectBondSrc (3*L) L)
  let D := graphFKDst (M:=M) (@orderedRectBondDst (3*L) L)
  have hI₁ (e) : (v₁ (src e)=S (e₁ e) ∧ v₁ (dst e)=D (e₁ e)) ∨
      (v₁ (src e)=D (e₁ e) ∧ v₁ (dst e)=S (e₁ e)) := by
    obtain ⟨h₁,h₂⟩ := orderedRectSwapMesh_incidence L L M e
    obtain ⟨h₃,h₄⟩ := orderedRectTranslateMesh_incidence (n:=L) (h:=L) (N:=3*L) (H:=L)
      (x₀:=L) (y₀:=0) M (by omega) (by omega) (orderedRectSwapMeshBonds L L M e)
    exact Or.inl ⟨(congrArg _ h₁).trans h₃,(congrArg _ h₂).trans h₄⟩
  have hI₂ (e) : (v₂ (src e)=S (e₂ e) ∧ v₂ (dst e)=D (e₂ e)) ∨
      (v₂ (src e)=D (e₂ e) ∧ v₂ (dst e)=S (e₂ e)) := by
    obtain ⟨h₃,h₄⟩ := orderedRectTranslateMesh_incidence (n:=L) (h:=L) (N:=3*L) (H:=L)
      (x₀:=2*t) (y₀:=0) M (by omega) (by omega) (orderedSquareQuarterMeshBonds L M e)
    rcases orderedSquareQuarterMesh_incidence L M e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨(congrArg _ h₁).trans h₃,(congrArg _ h₂).trans h₄⟩
    · exact Or.inr ⟨(congrArg _ h₁).trans h₄,(congrArg _ h₂).trans h₃⟩
  have he₁ (e) : graphFKCoupling M (fun _ => K) g e=graphFKCoupling M (fun _ => K) g (e₁ e) := by
    rcases e with ⟨(⟨u,v⟩|⟨u,v⟩),i⟩|⟨⟨u,v⟩,i⟩ <;> rfl
  have he₂ (e) : graphFKCoupling M (fun _ => K) g e=graphFKCoupling M (fun _ => K) g (e₂ e) := by
    rcases e with ⟨(⟨u,v⟩|⟨u,v⟩),i⟩|⟨⟨u,v⟩,i⟩ <;> rfl
  have hxa : v₁ (x,0)=(a,0) := by
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) rfl
    · change L+x.2.val=L
      omega
    · exact Nat.zero_add _
  have hya : v₁ (y,0)=(z,0) := by
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) rfl
    · change L+y.2.val=L+t
      omega
    · exact Nat.zero_add _
  have hxb : v₂ (x,0)=(b,0) := by
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) rfl
    · change 2*t+x.2.rev.val=L+2*t
      rw [Fin.val_rev]
      omega
    · exact Nat.zero_add _
  have hyb : v₂ (y,0)=(z,0) := by
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) rfl
    · change 2*t+y.2.rev.val=L+t
      rw [Fin.val_rev]
      omega
    · exact Nat.zero_add _
  have ha := h.trans (orderedAnnulusMeshSeam_embed M (@orderedRectBondSrc L L) (@orderedRectBondDst L L)
    (@orderedRectBondSrc (3*L) L) (@orderedRectBondDst (3*L) L) (fun _ => K) (fun _ => K)
    g hg (fun _ => hK) v₁ e₁ hI₁ he₁ x y a z hxa hya)
  have hb := h.trans (orderedAnnulusMeshSeam_embed M (@orderedRectBondSrc L L) (@orderedRectBondDst L L)
    (@orderedRectBondSrc (3*L) L) (@orderedRectBondDst (3*L) L) (fun _ => K) (fun _ => K)
    g hg (fun _ => hK) v₂ e₂ hI₂ he₂ x y b z hxb hyb)
  let Q := graphFKCoupling (V:=OrderedRectSite (3*L) L) (E:=OrderedRectBond (3*L) L) M (fun _ => K) g
  have hQ := graphFKCoupling_nonneg M _ g hg (fun _ => hK) (V:=OrderedRectSite (3*L) L) (E:=OrderedRectBond (3*L) L)
  have hAssoc := orderedFKWeightedEvent_increasing_assoc (fkFreeBondMarginal S D Q)
    (fkFreeBondMarginal_nonneg S D Q hQ) (fkFreePartition_pos S D Q hQ)
    (fkFreeBondMarginal_logsupermodular S D Q hQ)
    (fun w => fkIntrinsicConnected S D w (a,0) (z,0))
    (fun w => fkIntrinsicConnected S D w (b,0) (z,0))
    (fun _ _ h => fkIntrinsicConnected_mono h) (fun _ _ h => fkIntrinsicConnected_mono h)
  refine (mul_le_mul ha hb hp (hp.trans ha)).trans (hAssoc.trans ?_)
  apply orderedFKWeightedEvent_mono _ (fkFreeBondMarginal_nonneg S D Q hQ)
  exact fun _ h => Relation.EqvGen.trans _ _ _ h.1 (Relation.EqvGen.symm _ _ h.2)

end TFIMCKG
