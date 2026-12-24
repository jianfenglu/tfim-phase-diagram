module
public import TFIMCKG.OrderedAnnulusFourFaceEvent
public import TFIMCKG.OrderedAnnulusFaceUnion

/-! All four outgoing windows are compared with the same free
rectangle estimate, simultaneously at fine mesh in the single
ambient square probability law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators

def orderedAnnulusFourFaceGood (B n j M a : ℕ) (hB : j≤B)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool) : Prop :=
  ∀ i ∈ orderedAnnulusFourWindows j a, orderedAnnulusFaceTest B n j M a hB i w

theorem orderedAnnulusFourFaceGood_profile (B n j M a : ℕ) (hB : j≤B)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool) :
    let s := graphFKSrc (M:=M) (@orderedRectBondSrc (2*B) (2*B))
    let d := graphFKDst (M:=M) (@orderedRectBondDst (2*B) (2*B))
    let R := fun z : OrderedAnnulusRectVertex (2*B) (2*B) M =>
      j≤orderedAnnulusSiteRadius (B,B) z.1
    orderedAnnulusFourFaceGood B n j M a hB (orderedAnnulusRegionMask s d R w) ↔
      orderedAnnulusFourFaceGood B n j M a hB w := by
  unfold orderedAnnulusFourFaceGood
  exact forall_congr' (fun i => imp_congr_right (fun _ => orderedAnnulusFaceTest_profile B n j M a hB i w))

theorem orderedAnnulusFourFaceGood_contacts (B n j M a : ℕ) (hn : j<n) (hB : j≤B) (ha : 0<a)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (hw : orderedAnnulusFourFaceGood B n j M a hB w) :
    let s := graphFKSrc (M:=M) (@orderedRectBondSrc (2*B) (2*B))
    let d := graphFKDst (M:=M) (@orderedRectBondDst (2*B) (2*B))
    let R := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => j≤orderedAnnulusSiteRadius (B,B) u.1
    let S := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => orderedAnnulusSiteRadius (B,B) u.1=n
    let F := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => orderedAnnulusNoncorner (B,B) j u.1
    let m := orderedAnnulusRegionMask s d R w
    let Label := orderedAnnulusAmbientClockLabels (orderedAnnulusCenteredFit B j hB) m
    let Active := orderedAnnulusActiveLabels s d m S F
    orderedAnnulusGoodFaceWindows (2*j) a
      (fun p => ∃ k, (p%(8*j),k) ∈ orderedAnnulusFullContacts j M Label Active) := by
  dsimp only
  rw [show 8*j=4*(2*j) by ring]
  let s := graphFKSrc (M:=M) (@orderedRectBondSrc (2*B) (2*B))
  let d := graphFKDst (M:=M) (@orderedRectBondDst (2*B) (2*B))
  let R := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => j≤orderedAnnulusSiteRadius (B,B) u.1
  let S := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => orderedAnnulusSiteRadius (B,B) u.1=n
  let F := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => orderedAnnulusNoncorner (B,B) j u.1
  let m := orderedAnnulusRegionMask s d R w
  let Label := orderedAnnulusAmbientClockLabels (orderedAnnulusCenteredFit B j hB) m
  let Active := orderedAnnulusActiveLabels s d m S F
  exact orderedAnnulusGoodFaceWindows_from_four (L:=2*j) (a:=a)
    (C:=fun p => ∃ k, (p,k) ∈ orderedAnnulusFullContacts j M Label Active) (by
      intro q b hb hf
      have hMem : (q,b) ∈ orderedAnnulusFourWindows j a := by
        unfold orderedAnnulusFourWindows
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),hb,hf⟩⟩
      exact orderedAnnulusFaceTest_witness B n j M a hn hB ha q b hb hf w (hw _ hMem))

def orderedAnnulusSquareAverage (B M : ℕ) (K g : ℝ)
    (f : (OrderedAnnulusRectEdge (2*B) (2*B) M → Bool) → ℝ) : ℝ :=
  fkFreeAverage (graphFKSrc (@orderedRectBondSrc (2*B) (2*B)))
    (graphFKDst (@orderedRectBondDst (2*B) (2*B))) (graphFKCoupling M (fun _ => K) g) f

theorem orderedAnnulusRotatedFaceTest_eventually (B n j a : ℕ) (hB : j≤B) (i : Fin 4 × ℕ)
    (K g u : ℝ) (hK : 0≤K) (hg : 0<g)
    [MeasurableSpace (OrderedRectBond (2*B) (B-j) ⊕ OrderedRectSite (2*B) (B-j))]
    [MeasurableSingletonClass (OrderedRectBond (2*B) (B-j) ⊕ OrderedRectSite (2*B) (B-j))]
    (hu : orderedCircleFaceArmFailure orderedRectBondSrc orderedRectBondDst (fun _ => K) (fun _ => hK)
      g hg.le (orderedAnnulusOutSource B j a i.2) (orderedAnnulusOutTarget B n j) < u) :
    ∀ᶠ M : ℕ in atTop, orderedAnnulusSquareAverage B M K g
      (fun w => if ¬orderedAnnulusFaceTest B n j M a hB i w then 1 else 0) ≤ u := by
  let A := orderedAnnulusOutSource B j a i.2
  let T := orderedAnnulusOutTarget B n j
  have h := (tendsto_order.mp
    (orderedMeshFaceArmFailure_tendsto orderedRectBondSrc orderedRectBondDst
      (fun _ => K) (fun _ => hK) g hg A T)).2 u hu
  filter_upwards [h] with M hM
  let q := orderedAnnulusFaceRotation i.1
  let v := orderedAnnulusOutgoingSites B j M q hB
  let e := orderedAnnulusOutgoingBonds B j M q hB
  let s := graphFKSrc (M:=M) (@orderedRectBondSrc (2*B) (2*B))
  let d := graphFKDst (M:=M) (@orderedRectBondDst (2*B) (2*B))
  let Q := graphFKCoupling (V:=OrderedRectSite (2*B) (2*B)) (E:=OrderedRectBond (2*B) (2*B)) M (fun _ => K) g
  have hs := orderedAnnulusFace_bad_embed_unordered v e orderedRectBondSrc orderedRectBondDst s d
    (fun _ => K) g Q (graphFKCoupling_nonneg M _ g hg (fun _ => hK))
    (orderedAnnulusOutgoing_strength B j M q hB K g) (orderedAnnulusOutgoing_incidence B j M q hB) A T
  rw [orderedFKWeightedEvent_eq_average,orderedFKWeightedEvent_eq_average] at hs
  refine (show orderedAnnulusSquareAverage B M K g
      (fun w => if ¬orderedAnnulusFaceTest B n j M a hB i w then 1 else 0) =
    fkFreeAverage s d Q (fun w =>
      @ite ℝ (¬orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst A T (w ∘ e))
        (Classical.propDecidable _) 1 0) from ?_).le.trans (hs.trans ?_)
  · apply congrArg (fkFreeAverage s d Q)
    funext w
    by_cases hP : orderedAnnulusFaceTest B n j M a hB i w
    · have hQ : orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst A T (w ∘ e) := hP
      simp only [hP,hQ,not_true_eq_false,ite_false]
    · have hQ : ¬orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst A T (w ∘ e) := hP
      simp only [hP,hQ,not_false_eq_true,ite_true]
  · refine (show _ = orderedMeshFaceArmFailure orderedRectBondSrc orderedRectBondDst (fun _ => K) g A T M from ?_).le.trans hM.le
    unfold orderedMeshFaceArmFailure
    apply congrArg (fkFreeAverage (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (graphFKCoupling M (fun _ => K) g))
    funext w
    by_cases hw : orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst A T w <;> simp [hw]

theorem orderedAnnulusFourFaceFailure_eventually (B n j a : ℕ) (hB : j≤B)
    (K g u : ℝ) (hK : 0≤K) (hg : 0<g) (hu₀ : 0≤u)
    [MeasurableSpace (OrderedRectBond (2*B) (B-j) ⊕ OrderedRectSite (2*B) (B-j))]
    [MeasurableSingletonClass (OrderedRectBond (2*B) (B-j) ⊕ OrderedRectSite (2*B) (B-j))]
    (hu : ∀ i ∈ orderedAnnulusFourWindows j a,
      orderedCircleFaceArmFailure orderedRectBondSrc orderedRectBondDst (fun _ => K) (fun _ => hK)
        g hg.le (orderedAnnulusOutSource B j a i.2) (orderedAnnulusOutTarget B n j) < u) :
    ∀ᶠ M : ℕ in atTop, orderedAnnulusSquareAverage B M K g
      (fun w => if ¬orderedAnnulusFourFaceGood B n j M a hB w then 1 else 0) ≤ (8*j:ℕ)*u := by
  have h := orderedAnnulus_finite_mesh_threshold (orderedAnnulusFourWindows j a) _
    (fun i hi => orderedAnnulusRotatedFaceTest_eventually B n j a hB i K g u hK hg (hu i hi))
  filter_upwards [h] with M hM
  have hu' := orderedAnnulus_face_union (graphFKSrc (@orderedRectBondSrc (2*B) (2*B)))
    (graphFKDst (@orderedRectBondDst (2*B) (2*B))) (graphFKCoupling M (fun _ => K) g)
    (graphFKCoupling_nonneg M _ g hg (fun _ => hK)) (orderedAnnulusFourWindows j a)
    (orderedAnnulusFaceTest B n j M a hB) u hM
  have hc : ((orderedAnnulusFourWindows j a).card:ℝ) ≤ ((8*j:ℕ):ℝ) := by exact_mod_cast orderedAnnulusFourWindows_card j a
  refine (show orderedAnnulusSquareAverage B M K g
    (fun w => if ¬orderedAnnulusFourFaceGood B n j M a hB w then 1 else 0) =
    orderedAnnulusSquareAverage B M K g
      (fun w => if ¬∀ i ∈ orderedAnnulusFourWindows j a, orderedAnnulusFaceTest B n j M a hB i w then 1 else 0)
      from ?_).le.trans (hu'.trans (mul_le_mul_of_nonneg_right hc hu₀))
  apply congrArg (orderedAnnulusSquareAverage B M K g)
  funext w
  by_cases hp : orderedAnnulusFourFaceGood B n j M a hB w
  · have he : ∀ i ∈ orderedAnnulusFourWindows j a, orderedAnnulusFaceTest B n j M a hB i w := hp
    rw [ite_eq_right (not_not.mpr hp),ite_eq_right (not_not.mpr he)]
  · have he : ¬∀ i ∈ orderedAnnulusFourWindows j a, orderedAnnulusFaceTest B n j M a hB i w := hp
    rw [ite_eq_left hp,ite_eq_left he]

end TFIMCKG
