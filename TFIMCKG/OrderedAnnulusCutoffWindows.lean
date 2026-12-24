module
public import TFIMCKG.OrderedAnnulusPhysicalContact

/-! Turn the actual mesh seam-to-seam rate into a length-product
rate for two physical contact windows. Works on one bond for
disjoint time windows, with no extra independent-edge assumption. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 650000

local instance (priority := high) orderedAnnulusPhysicalContactDecEqCutoff (V E : Type*) (M : ℕ) :
    DecidableEq (GraphFKEdge V E M) := Classical.decEq _

variable {E V G : Type*} [Fintype E] [Fintype V] [Fintype G]

private theorem orderedAnnulusBridgeCell_mem_cutoff {E V : Type*} {M : ℕ}
    (e : E) (I : Finset (Fin (M+1))) {f : GraphFKEdge V E M}
    (h : f ∈ orderedMeshBridgeCells M V e I) : ∃ t ∈ I, f = .inl (e,t) := by
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp h
  exact ⟨t,ht,he.symm⟩

theorem orderedAnnulusTwoBridgeWindows_cutoff {M : ℕ}
    (s d : E → V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (g : ℝ) (hg : 0 < g)
    (sG dG : G → GraphFKVertex V M) (J : GraphFKEdge V E M ⊕ G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (Sum.elim (graphFKSrc s) sG) (Sum.elim (graphFKDst d) dG)
      J) b)
    (mask : (GraphFKEdge V E M → Bool) → GraphFKEdge V E M → Bool)
    (hMask : Monotone mask)
    (U T : GraphFKVertex V M → Prop) (u₁ x₁ u₂ x₂ : V) (e₁ e₂ : E)
    (I₁ I₂ : Finset (Fin (M+1)))
    (hD : Disjoint (orderedMeshBridgeCells M V e₁ I₁) (orderedMeshBridgeCells M V e₂ I₂))
    (hi₁ : (s e₁ = u₁ ∧ d e₁ = x₁) ∨ (d e₁ = u₁ ∧ s e₁ = x₁))
    (hi₂ : (s e₂ = u₂ ∧ d e₂ = x₂) ∨ (d e₂ = u₂ ∧ s e₂ = x₂))
    (hU : ∀ t ∈ I₁, U (u₁,t)) (hT : ∀ t ∈ I₂, T (u₂,t))
    (hKeep : ∀ a f, f ∈
      (orderedMeshBridgeCells M V e₁ I₁ ∪ orderedMeshBridgeCells M V e₂ I₂) ∪
      (orderedMeshTimeCells M E x₁ ∪ orderedMeshTimeCells M E x₂) → a f = true → mask a f = true)
    (hWeights : ∀ f, f ∈
      (orderedMeshBridgeCells M V e₁ I₁ ∪ orderedMeshBridgeCells M V e₂ I₂) ∪
      (orderedMeshTimeCells M E x₁ ∪ orderedMeshTimeCells M E x₂) →
      J (.inl f) = graphFKCoupling M K g f)
    (p : ℝ) (hp : 0 ≤ p)
    (hMid : p ≤ orderedFKWeightedEvent
      (fun a => fkBoundarySliceWeight (Sum.elim (graphFKSrc s) sG) (Sum.elim (graphFKDst d) dG)
        J (a,b))
      (fun a => fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) (mask a) (x₁,0) (x₂,0))) :
    let v₁ := (I₁.card:ℝ)/((M:ℝ)+1)
    let v₂ := (I₂.card:ℝ)/((M:ℝ)+1)
    ((1-Real.exp (-K e₁))*v₁) * ((1-Real.exp (-K e₂))*v₂) * (Real.exp (-4*g)*p) ≤
      orderedFKWeightedEvent
        (fun a => fkBoundarySliceWeight (Sum.elim (graphFKSrc s) sG) (Sum.elim (graphFKDst d) dG)
          J (a,b))
        (fun a => ∃ u v, U u ∧ T v ∧ fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) (mask a) u v) := by
  dsimp only
  let S₁ := orderedMeshBridgeCells M V e₁ I₁
  let S₂ := orderedMeshBridgeCells M V e₂ I₂
  let C₁ := orderedMeshTimeCells M E x₁
  let C₂ := orderedMeshTimeCells M E x₂
  let C := C₁ ∪ C₂
  let S := Sum.elim (graphFKSrc s) sG
  let D := Sum.elim (graphFKDst d) dG
  let old (e : GraphFKEdge V E M) := (if e ∈ S₁ then u₁ else u₂,orderedAnnulusMeshEdgeTime e)
  let fresh (e : GraphFKEdge V E M) := (if e ∈ S₁ then x₁ else x₂,orderedAnnulusMeshEdgeTime e)
  have hInc (f) (hf : f ∈ S₁ ∪ S₂) :
      (S (.inl f) = old f ∧ D (.inl f) = fresh f) ∨
      (D (.inl f) = old f ∧ S (.inl f) = fresh f) := by
    rcases Finset.mem_union.mp hf with he|he
    · obtain ⟨t,_,rfl⟩ := orderedAnnulusBridgeCell_mem_cutoff e₁ I₁ he
      rcases hi₁ with ⟨hs,hd⟩|⟨hd,hs⟩
      · exact Or.inl (by simpa [S,D,old,fresh,he,orderedAnnulusMeshEdgeTime,graphFKSrc,graphFKDst,hs,hd])
      · exact Or.inr (by simpa [S,D,old,fresh,he,orderedAnnulusMeshEdgeTime,graphFKSrc,graphFKDst,hs,hd])
    · have he' : f ∉ S₁ := fun h => Finset.disjoint_left.mp hD h he
      obtain ⟨t,_,rfl⟩ := orderedAnnulusBridgeCell_mem_cutoff e₂ I₂ he
      rcases hi₂ with ⟨hs,hd⟩|⟨hd,hs⟩
      · exact Or.inl (by simpa [S,D,old,fresh,he',orderedAnnulusMeshEdgeTime,graphFKSrc,graphFKDst,hs,hd])
      · exact Or.inr (by simpa [S,D,old,fresh,he',orderedAnnulusMeshEdgeTime,graphFKSrc,graphFKDst,hs,hd])
  have hOld₁ (f) (hf : f ∈ S₁) : U (old f) := by
    obtain ⟨t,ht,rfl⟩ := orderedAnnulusBridgeCell_mem_cutoff e₁ I₁ hf
    simpa [old,hf,orderedAnnulusMeshEdgeTime] using hU t ht
  have hOld₂ (f) (hf : f ∈ S₂) : T (old f) := by
    have hf' : f ∉ S₁ := fun h => Finset.disjoint_left.mp hD h hf
    obtain ⟨t,ht,rfl⟩ := orderedAnnulusBridgeCell_mem_cutoff e₂ I₂ hf
    simpa [old,hf',orderedAnnulusMeshEdgeTime] using hT t ht
  have hConn₁ (a) (ha : orderedFKAllValue C true a) (f) (hf : f ∈ S₁) :
      fkIntrinsicConnected (S ∘ Sum.inl) (D ∘ Sum.inl) (mask a) (fresh f) (x₁,0) := by
    have hC : orderedMeshClearColumn (mask a) x₁ :=
      (orderedMeshTimeCells_char M x₁ (mask a)).mp (fun e he =>
        hKeep a e (Finset.mem_union_right _ (Finset.mem_union_left _ he))
          (ha e (Finset.mem_union_left _ he)))
    have h := orderedMeshClearColumn_seam s d (mask a) x₁ hC (orderedAnnulusMeshEdgeTime f)
    simpa only [fresh,hf,ite_true,S,D,Function.comp_def,Sum.elim_inl,fkIntrinsicConnected] using Relation.EqvGen.symm _ _ h
  have hConn₂ (a) (ha : orderedFKAllValue C true a) (f) (hf : f ∈ S₂) :
      fkIntrinsicConnected (S ∘ Sum.inl) (D ∘ Sum.inl) (mask a) (fresh f) (x₂,0) := by
    have hf' : f ∉ S₁ := fun h => Finset.disjoint_left.mp hD h hf
    have hC : orderedMeshClearColumn (mask a) x₂ :=
      (orderedMeshTimeCells_char M x₂ (mask a)).mp (fun e he =>
        hKeep a e (Finset.mem_union_right _ (Finset.mem_union_right _ he))
          (ha e (Finset.mem_union_right _ he)))
    have h := orderedMeshClearColumn_seam s d (mask a) x₂ hC (orderedAnnulusMeshEdgeTime f)
    simpa only [fresh,hf',ite_false,S,D,Function.comp_def,Sum.elim_inl,fkIntrinsicConnected] using Relation.EqvGen.symm _ _ h
  have hj := @orderedFKExteriorSlice_joinMaskedWindows (GraphFKEdge V E M) (GraphFKVertex V M) G
    inferInstance inferInstance inferInstance S D J hJ b hb mask hMask
    U T (x₁,0) (x₂,0) S₁ S₂ C p hp old fresh hInc
    (fun a e he => hKeep a e (Finset.mem_union_left _ he)) hOld₁ hOld₂ hConn₁ hConn₂ hMid
  have hS₁ : (∑ e ∈ S₁, J (.inl e)) = K e₁*((I₁.card:ℝ)/((M:ℝ)+1)) :=
    calc
      _ = ∑ e ∈ S₁, graphFKCoupling M K g e := Finset.sum_congr rfl
        (fun e he => hWeights e (Finset.mem_union_left _ (Finset.mem_union_left _ he)))
      _ = _ := orderedAnnulus_windowSum M K g e₁ I₁
  have hS₂ : (∑ e ∈ S₂, J (.inl e)) = K e₂*((I₂.card:ℝ)/((M:ℝ)+1)) :=
    calc
      _ = ∑ e ∈ S₂, graphFKCoupling M K g e := Finset.sum_congr rfl
        (fun e he => hWeights e (Finset.mem_union_left _ (Finset.mem_union_right _ he)))
      _ = _ := orderedAnnulus_windowSum M K g e₂ I₂
  rw [hS₁,hS₂] at hj
  apply le_trans _ hj
  have hv₁ := orderedAnnulus_meshWindowFraction_mem_Icc M I₁
  have hv₂ := orderedAnnulus_meshWindowFraction_mem_Icc M I₂
  have hn (e : E) : 0 ≤ 1-Real.exp (-K e) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hK e)))
  have hL₁ := orderedAnnulus_windowLinear (K:=K e₁) hv₁.1 hv₁.2
  have hL₂ := orderedAnnulus_windowLinear (K:=K e₂) hv₂.1 hv₂.2
  have hCn : Real.exp (-4*g) ≤ ∏ e ∈ C, orderedFKOpenLower (J (.inl e)) :=
    calc
      _ ≤ ∏ e ∈ C, orderedFKOpenLower (graphFKCoupling M K g e) :=
        orderedAnnulus_clearTwoColumnsProduct_ge M K g hg x₁ x₂
      _ = _ := Finset.prod_congr rfl (fun e he => by
        rw [hWeights e (Finset.mem_union_right _ he)])
  exact mul_le_mul
    (mul_le_mul hL₁ hL₂ (mul_nonneg (hn e₂) hv₂.1) ((mul_nonneg (hn e₁) hv₁.1).trans hL₁))
    (mul_le_mul_of_nonneg_right hCn hp)
    (mul_nonneg (Real.exp_pos _).le hp)
    (mul_nonneg ((mul_nonneg (hn e₁) hv₁.1).trans hL₁) ((mul_nonneg (hn e₂) hv₂.1).trans hL₂))

end TFIMCKG
