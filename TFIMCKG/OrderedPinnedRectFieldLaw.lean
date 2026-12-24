module
public import TFIMCKG.OrderedPinnedRectStripIso
public import TFIMCKG.OrderedPinnedEventIsometry

/-! The actual pressure law at hard exterior plus pins, with side
bonds removed, is exactly the reduced rectangle at two finite fields
of the bond strength. This holds on the mesh and in true continuum. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology
set_option maxHeartbeats 450000

section Ghost
variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

theorem orderedGhostEventProbability_eq_permanentPin (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (B : H → ℝ) (g : ℝ) (P : (GraphFKEdge V E M → Bool) → Prop) :
    fkGhostEventProbability (Sum.inl ∘ graphFKSrc s) (Sum.inl ∘ graphFKDst d)
      (fun e => .inl (line e.1,e.2)) (fun _ => .inr ())
      (graphFKCoupling M J g) (ghostLineMeshDirections M B) P 1 =
    fkPinnedEventProbability (ghostTrotterSrc s line) (ghostTrotterDst d)
      ∅ (orderedRightPins _ Unit) (ghostTrotterStrength M J g B) (fun a => P (a ∘ Sum.inl)) := by
  classical
  let S := ghostTrotterSrc (n:=M) s line
  let D := ghostTrotterDst (H:=H) (n:=M) d
  let K := ghostTrotterStrength (V:=V) M J g B
  let W := ghostPermanentPlusWeight M s d line J B g
  have hV : Sum.elim (Sum.inl ∘ graphFKSrc (M:=M) s)
      (fun e : H × Fin (M+1) => (Sum.inl (line e.1,e.2) : GhostTrotterVertex V M)) = S := by
    funext e
    cases e <;> rfl
  have hD : Sum.elim (Sum.inl ∘ graphFKDst (M:=M) d)
       (fun _ : H × Fin (M+1) => (Sum.inr () : GhostTrotterVertex V M)) = D := by
    funext e
    cases e <;> rfl
  have hK : fkAddGhostCoupling (graphFKCoupling (V:=V) M J g) (ghostLineMeshDirections M B) 1 = K := by
    funext e
    rcases e with e|⟨j,k⟩
    · rfl
    · simp [fkAddGhostCoupling,ghostLineMeshDirections,K,ghostTrotterStrength]
  have hf (a : GhostTrotterEdge V E H M → Bool) :
      fkPinnedBondWeight S D ∅ (orderedRightPins _ Unit) K true a = W a := by
    rw [orderedRightPins_weight_sum]
    unfold W ghostPermanentPlusWeight
    let e : {z : GhostTrotterVertex V M → Bool // ∀ p, z (.inr p) = true} ≃ permanentGhostPlus V M :=
      Equiv.subtypeEquivRight (fun z => ⟨fun h => h (), fun h p => by cases p; exact h⟩)
    have he := Fintype.sum_equiv e
      (fun z => fkJointWeight S D K a z.val)
      (fun z => fkJointWeight S D K a z.val)
      (fun _ => rfl)
    convert he using 1
    all_goals
      apply Finset.sum_congr (by ext z; simp)
      intro z _
      rfl
  unfold fkGhostEventProbability fkPinnedEventProbability
  dsimp only
  rw [hV,hD,hK]
  have hFree (a : GhostTrotterEdge V E H M → Bool) : fkFreeBondMarginal S D K a = 2*W a :=
    ghostPermanent_fkFree_eq_twice_plus M s d line J B g a
  calc
    _ = (2 * ∑ a : GhostTrotterEdge V E H M → Bool, if P (a ∘ Sum.inl) then W a else 0) /
        (2 * ∑ a, W a) := by
      apply congrArg₂ (· / ·)
      · rw [Finset.mul_sum]
        apply Finset.sum_congr (by ext a; simp)
        intro a _
        by_cases h : P (a ∘ Sum.inl) <;> simp [h,hFree a]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr (by ext a; simp)
        intro a _
        exact hFree a
    _ = _ := by
      rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
      apply congrArg₂ (· / ·)
      · apply Finset.sum_congr (by ext a; simp)
        intro a _
        by_cases h : P (a ∘ Sum.inl)
        · simpa only [h,ite_true] using (hf a).symm
        · simp [h]
      · apply Finset.sum_congr (by ext a; simp)
        intro a _
        exact (hf a).symm

theorem orderedGhostEventProbability_scale (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (g t : ℝ) (P : (GraphFKEdge V E M → Bool) → Prop) :
    fkGhostEventProbability (Sum.inl ∘ graphFKSrc s) (Sum.inl ∘ graphFKDst d)
      (fun e => .inl (line e.1,e.2)) (fun _ => .inr ())
      (graphFKCoupling M J g) (ghostLineMeshDirections M (fun _ => t)) P 1 =
    fkGhostEventProbability (Sum.inl ∘ graphFKSrc s) (Sum.inl ∘ graphFKDst d)
      (fun e => .inl (line e.1,e.2)) (fun _ => .inr ())
      (graphFKCoupling M J g) (ghostLineMeshDirections M (fun _ => 1)) P t := by
  have hK : fkAddGhostCoupling (graphFKCoupling (V:=V) M J g) (ghostLineMeshDirections M (fun _ : H => t)) 1 =
      fkAddGhostCoupling (graphFKCoupling (V:=V) M J g) (ghostLineMeshDirections M (fun _ : H => 1)) t := by
    funext e
    rcases e with e|⟨j,k⟩
    · rfl
    · simp [fkAddGhostCoupling,ghostLineMeshDirections,div_eq_mul_inv]
  unfold fkGhostEventProbability
  rw [hK]

end Ghost

theorem orderedPinnedRectMesh_eq_two_fields (n h M p q : ℕ) (hpq : p ≤ q) (hq : q ≤ h) (K g : ℝ) :
    rectCutNoCrossProbability n (h+1) M (p+1) (q+1) K g =
    ghostMeshLineNoCross M orderedRectBondSrc orderedRectBondDst (orderedPinRectRow n h)
      (fun _ => K) (fun _ => 1) g (orderedRectStripMask 0 n p q)
      (fun z => z.2.val = p) (fun z => z.2.val = q) K := by
  classical
  let V := orderedPinRectMeshVertices n h M
  let E := orderedPinRectMeshEdges n h M
  let s := orderedPinRectMeshSrc n h M
  let d := orderedPinRectMeshDst n h M
  let J := ghostTrotterStrength (V := OrderedRectSite n h) (E := OrderedRectBond n h)
    (H := OrderedFieldRowIndex n) M (fun _ => K) g (fun _ => K)
  let F := orderedPinRectDropStrength h n M g
  let Q (w : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool) :=
    ¬ meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst (orderedRectStripMask 0 n p q)
      (fun z => z.2.val = p) (fun z => z.2.val = q) w
  let Qg (w : OrderedPinRectKept n h M → Bool) := Q (w ∘ Sum.inl)
  have hE : orderedIncidenceIso V E s d (graphFKSrc rectPinSrc) (graphFKDst rectPinDst) := fun e =>
    Or.inl ⟨Equiv.apply_symm_apply V _,Equiv.apply_symm_apply V _⟩
  have hq' (w : GraphFKEdge (RectPinVertex n (h+1)) (RectPinEdge n (h+1)) M → Bool) :
      Qg ((w ∘ E) ∘ Sum.inl) ↔ ¬rectIntrinsicCross (p+1) (q+1) w :=
    (orderedPinRectCoreMesh_cross_iso n h M p q hpq hq w).not.symm
  unfold rectCutNoCrossProbability
  rw [← orderedPinnedEventProbability_iso V E s d (graphFKSrc rectPinSrc) (graphFKDst rectPinDst)
    (Sum.elim J F) (graphFKCoupling M (rectCutCouplings n (h+1) K) g)
    ∅ (orderedRightPins _ _) (graphPinColumns M (rectPinBottom n (h+1)))
    (graphPinColumns M (rectPinPositive n (h+1))) hE
    (fun e => (orderedPinRectMeshStrength_eq n h M K g e).symm)
    (fun v => by simpa using (orderedPinRectMeshVertex_pins n h M v).symm)
    (fun w => Qg (w ∘ Sum.inl)) (fun w => ¬rectIntrinsicCross (p+1) (q+1) w) hq']
  rw [orderedHardPinCollapse_event s d J F (orderedPinRectMeshDrop n h M g)]
  rw [orderedPinnedEventProbability_iso (Equiv.refl _) (Equiv.refl (OrderedPinRectKept n h M))
    _ _ (ghostTrotterSrc orderedRectBondSrc (orderedPinRectRow n h)) (ghostTrotterDst orderedRectBondDst)
    J J ∅ (orderedRightPins _ Unit) ∅ (orderedRightPins _ Unit)
    (orderedPinRectMeshCollapsedIncidence n h M) (fun _ => rfl) (fun _ => Iff.rfl) Qg Qg (fun _ => Iff.rfl)]
  rw [← orderedGhostEventProbability_eq_permanentPin M orderedRectBondSrc orderedRectBondDst
    (orderedPinRectRow n h) (fun _ => K) (fun _ => K) g Q]
  exact orderedGhostEventProbability_scale M orderedRectBondSrc orderedRectBondDst (orderedPinRectRow n h)
    (fun _ => K) g K Q

section Continuum
variable {n h : ℕ}
variable [MeasurableSpace (RectPinEdge n (h+1) ⊕ RectPinVertex n (h+1))]
variable [MeasurableSingletonClass (RectPinEdge n (h+1) ⊕ RectPinVertex n (h+1))]
variable [MeasurableSpace ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit))]
variable [MeasurableSingletonClass ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit))]

theorem orderedPinnedRectContinuum_eq_two_fields (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ h)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    rectPoissonCutNoCross n (h+1) (p+1) (q+1) K g hK hg.le =
    ghostContinuumLineNoCross orderedRectBondSrc orderedRectBondDst (orderedPinRectRow n h)
      (fun _ => K) (fun _ => 1) g (orderedRectStripMask 0 n p q)
      (fun z => z.2.val = p) (fun z => z.2.val = q) K (fun _ => hK) (fun _ => zero_le_one) hg.le hK := by
  apply tendsto_nhds_unique (rectCutNoCross_tendsto_physical n (h+1) (p+1) (q+1) (by omega) K g hK hg)
  apply (ghostMeshLineNoCross_tendsto_continuum orderedRectBondSrc orderedRectBondDst
    (orderedPinRectRow n h) (fun _ => K) (fun _ => 1) g (orderedRectStripMask 0 n p q)
    (fun z => z.2.val = p) (fun z => z.2.val = q) K (fun _ => hK) (fun _ => zero_le_one) hg hK).congr
  exact fun M => (orderedPinnedRectMesh_eq_two_fields n h M p q hpq hq K g).symm

end Continuum
end TFIMCKG
