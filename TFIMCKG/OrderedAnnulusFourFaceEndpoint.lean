module
public import TFIMCKG.OrderedAnnulusFourFaceWindows
public import TFIMCKG.OrderedAnnulusPerimeterMetric

/-! Identify each outgoing window's rod with the very same
perimeter clock queried by the measured joining/death tests. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedAnnulusFourFace_endpoint (B j M : ℕ) (hB : j≤B)
    (q : Fin 4) (x : OrderedRectSite (2*B) (B-j))
    (hx : x.2.val=0) (a : ℕ) (ha : a<2*j) (hX : x.1.val=B+j-a)
    (t : Fin (M+1)) :
    orderedAnnulusOutgoingSites B j M (orderedAnnulusFaceRotation q) hB (x,t) =
      orderedAnnulusAmbientClockVertex M (orderedAnnulusCenteredFit B j hB) (2*j*q.val+a) t := by
  have hj : 0<2*j := by omega
  have hIdx : orderedAnnulusFaceIndex j (2*j*q.val+a)=q.val := by
    unfold orderedAnnulusFaceIndex
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ hj,Nat.div_eq_of_lt ha,zero_add]
  have hOff : orderedAnnulusFaceOffset j (2*j*q.val+a)=a := by
    unfold orderedAnnulusFaceOffset
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  unfold orderedAnnulusAmbientClockVertex
  rw [hIdx,hOff]
  have hCoords := orderedAnnulusFaceSite_boundaryCoords q ha.le
  have h₁ : (orderedAnnulusFaceSite j q.val a 0).1.val =
      (![(a,0),(2*j,a),(2*j-a,2*j),(0,2*j-a)] q).1 := congrArg Prod.fst hCoords
  have h₂ : (orderedAnnulusFaceSite j q.val a 0).2.val =
      (![(a,0),(2*j,a),(2*j-a,2*j),(0,2*j-a)] q).2 := congrArg Prod.snd hCoords
  apply Prod.ext
  · apply Prod.ext <;> apply Fin.ext
    all_goals
      unfold orderedAnnulusOutgoingSites orderedAnnulusAmbientSites
      simp only [Function.Embedding.trans_apply,orderedAnnulusTurn_fst]
    · change
        (orderedIterateEmbedding (orderedSquareQuarterSites (2*B)).toEmbedding
          (orderedAnnulusFaceRotation q) ((orderedRectTranslateSites (x₀:=0) (y₀:=B+j) (by omega) (by omega)) x)).1.val =
        B-j+(orderedAnnulusFaceSite j q.val a 0).1.val
      rw [h₁]
      fin_cases q <;>
        simp [orderedAnnulusFaceRotation,orderedIterateEmbedding,orderedSquareQuarterSites,
          orderedRectTranslateSites,Fin.val_rev,Function.Embedding.trans_apply,hX,hx] <;> omega
    · change
        (orderedIterateEmbedding (orderedSquareQuarterSites (2*B)).toEmbedding
          (orderedAnnulusFaceRotation q) ((orderedRectTranslateSites (x₀:=0) (y₀:=B+j) (by omega) (by omega)) x)).2.val =
        B-j+(orderedAnnulusFaceSite j q.val a 0).2.val
      rw [h₂]
      fin_cases q <;>
        simp [orderedAnnulusFaceRotation,orderedIterateEmbedding,orderedSquareQuarterSites,
          orderedRectTranslateSites,Fin.val_rev,Function.Embedding.trans_apply,hX,hx] <;> omega
  · unfold orderedAnnulusOutgoingSites orderedAnnulusAmbientSites
    simp only [Function.Embedding.trans_apply]
    change (orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*B) M).toEmbedding
      (orderedAnnulusFaceRotation q) ((orderedRectTranslateSites (x₀:=0) (y₀:=B+j) (by omega) (by omega)) x,t)).2=t
    rw [orderedSquareQuarterIter_meshSites_time]

theorem orderedAnnulusFourFace_noncorner (B j M : ℕ) (hB : j≤B) (q : Fin 4)
    (a : ℕ) (ha : 0<a) (haj : a<2*j) (t : Fin (M+1)) :
    orderedAnnulusNoncorner (B,B) j
      (orderedAnnulusAmbientClockVertex M (orderedAnnulusCenteredFit B j hB) (2*j*q.val+a) t).1 := by
  have hj : 0<2*j := by omega
  have hIdx : orderedAnnulusFaceIndex j (2*j*q.val+a)=q.val := by
    unfold orderedAnnulusFaceIndex
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ hj,Nat.div_eq_of_lt haj,zero_add]
  have hOff : orderedAnnulusFaceOffset j (2*j*q.val+a)=a := by
    unfold orderedAnnulusFaceOffset
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt haj]
  unfold orderedAnnulusAmbientClockVertex
  rw [hIdx,hOff]
  have hCoords := orderedAnnulusFaceSite_boundaryCoords q haj.le
  have h₁ : (orderedAnnulusFaceSite j q.val a 0).1.val =
      (![(a,0),(2*j,a),(2*j-a,2*j),(0,2*j-a)] q).1 := congrArg Prod.fst hCoords
  have h₂ : (orderedAnnulusFaceSite j q.val a 0).2.val =
      (![(a,0),(2*j,a),(2*j-a,2*j),(0,2*j-a)] q).2 := congrArg Prod.snd hCoords
  let x := B-j+(orderedAnnulusFaceSite j q.val a 0).1.val
  let y := B-j+(orderedAnnulusFaceSite j q.val a 0).2.val
  change ((max (x-B) (B-x)=j ∧ max (y-B) (B-y)<j) ∨
    (max (y-B) (B-y)=j ∧ max (x-B) (B-x)<j))
  unfold x y
  rw [h₁,h₂]
  fin_cases q <;> simp <;> omega

end TFIMCKG
