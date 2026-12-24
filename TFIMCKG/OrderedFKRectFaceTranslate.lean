module
public import TFIMCKG.OrderedPlainStripLaw

/-! A translated interior physical subrectangle supplies a whole
column arm under domain comparison, with arbitrary source and target
subsets and their exact transported masks. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

/-- Forward injection of literal intrinsic paths. Adding exterior
connections does not invalidate an already existing path. -/
theorem orderedIntrinsicConnected_map_forward {V W E F : Type*}
    (v : V → W) (f : E → F) (s d : E → V) (S D : F → W)
    (u : E → Bool) (w : F → Bool)
    (hInc : ∀ e, v (s e) = S (f e) ∧ v (d e) = D (f e))
    (hOpen : ∀ e, u e = true → w (f e) = true)
    {x y : V} (hc : fkIntrinsicConnected s d u x y) : fkIntrinsicConnected S D w (v x) (v y) := by
  induction hc with
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ h₁ h₂ => exact Relation.EqvGen.trans _ _ _ h₁ h₂
  | rel x y he =>
    obtain ⟨e,he,rfl,rfl⟩ := he
    exact Relation.EqvGen.rel _ _ ⟨f e,hOpen e he,(hInc e).1.symm,(hInc e).2.symm⟩

theorem orderedFKRectFaceTranslate_noCross_mesh {M n h N H x₀ y₀ : ℕ}
    (hx : x₀+n ≤ N) (hy : y₀+h ≤ H)
    (m : OrderedRectBond n h → Bool) (m' : OrderedRectBond N H → Bool)
    (A B : OrderedRectSite n h → Prop) (A' B' : OrderedRectSite N H → Prop)
    (hA : ∀ x, A x → A' (orderedRectTranslateSites hx hy x))
    (hB : ∀ x, B x → B' (orderedRectTranslateSites hx hy x))
    (hMask : ∀ e, m e = true → m' (orderedRectTranslateBonds hx hy e) = true)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    orderedPlainMeshNoCross M orderedRectBondSrc orderedRectBondDst (fun _ => K) g m' A' B' ≤
      orderedPlainMeshNoCross M orderedRectBondSrc orderedRectBondDst (fun _ => K) g m A B := by
  let v := orderedRectTranslateMeshSites M hx hy
  let e := orderedRectTranslateMeshBonds M hx hy
  let src := graphFKSrc (M:=M) (@orderedRectBondSrc n h)
  let dst := graphFKDst (M:=M) (@orderedRectBondDst n h)
  let bigSrc := graphFKSrc (M:=M) (@orderedRectBondSrc N H)
  let bigDst := graphFKDst (M:=M) (@orderedRectBondDst N H)
  let Q : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → ℝ :=
    graphFKCoupling M (fun _ => K) g
  let Q' : GraphFKEdge (OrderedRectSite N H) (OrderedRectBond N H) M → ℝ :=
    graphFKCoupling M (fun _ => K) g
  let f (w : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool) : ℝ :=
    if ¬meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m A B w then 1 else 0
  let F (w : GraphFKEdge (OrderedRectSite N H) (OrderedRectBond N H) M → Bool) : ℝ :=
    if ¬meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m' A' B' w then 1 else 0
  have hQ (i) : Q i = Q' (e i) := by rcases i with i|i <;> rfl
  have hQ₀ := graphFKCoupling_nonneg M (fun _ : OrderedRectBond N H => K) g hg (fun _ => hK)
    (V := OrderedRectSite N H)
  have hf : Antitone f := by
    intro a b hab
    by_cases ha : meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m A B a
    · obtain ⟨x,y,hx,hy,hc⟩ := ha
      have hmono : maskedGraphMesh m a ≤ maskedGraphMesh m b := by
        intro i
        rcases i with ⟨e,t⟩|⟨x,t⟩
        · cases hm : m e
          · simp [maskedGraphMesh,hm]
          · simpa [maskedGraphMesh,hm] using hab (.inl (e,t))
        · exact hab (.inr (x,t))
      have hb : meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m A B b :=
        ⟨x,y,hx,hy,fkIntrinsicConnected_mono hmono hc⟩
      have ha' : meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m A B a := ⟨x,y,hx,hy,hc⟩
      simp [f,ha',hb]
    · simpa [f,ha] using (show f b ≤ 1 from by unfold f; split <;> norm_num)
  have hsmall := orderedFKAverage_injective_decreasing v e src dst bigSrc bigDst Q Q'
    (fun j => Or.inl (orderedRectTranslateMesh_incidence M hx hy j)) hQ hQ₀ f hf (by intro w; unfold f; split <;> norm_num)
  have hF (w) : F w ≤ f (w ∘ e) := by
    by_cases h : meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m A B (w ∘ e)
    · obtain ⟨x,y,hx',hy',hc⟩ := h
      have hOpen (j) (hj : maskedGraphMesh m (w ∘ e) j = true) :
          maskedGraphMesh m' w (e j) = true := by
        rcases j with ⟨j,t⟩|⟨z,t⟩
        · have hj₀ : m j = true ∧ w (e (.inl (j,t))) = true := Bool.and_eq_true_iff.mp hj
          change (m' (orderedRectTranslateBonds hx hy j) && w (e (.inl (j,t)))) = true
          exact Bool.and_eq_true_iff.mpr ⟨hMask j hj₀.1,hj₀.2⟩
        · exact hj
      have hc' := orderedIntrinsicConnected_map_forward v e src dst bigSrc bigDst
        (maskedGraphMesh m (w ∘ e)) (maskedGraphMesh m' w)
        (orderedRectTranslateMesh_incidence M hx hy) hOpen hc
      have hub : meshMaskedColumnCross orderedRectBondSrc orderedRectBondDst m' A' B' w :=
        ⟨v x,v y,hA _ hx',hB _ hy',hc'⟩
      have huo : 0 ≤ f (w ∘ e) := by unfold f; split <;> norm_num
      simpa [F,hub] using huo
    · simpa [f,h] using (show F w ≤ 1 from by unfold F; split <;> norm_num)
  have hE : fkFreeAverage bigSrc bigDst Q' F ≤ fkFreeAverage bigSrc bigDst Q' (fun w => f (w ∘ e)) := by
    unfold fkFreeAverage
    apply div_le_div_of_nonneg_right _ (fkFreePartition_pos _ _ _ hQ₀).le
    apply Finset.sum_le_sum
    intro w _
    exact mul_le_mul_of_nonneg_left (hF w) (fkFreeBondMarginal_nonneg _ _ _ hQ₀ w)
  exact hE.trans hsmall

theorem orderedFKRectFaceTranslate_noCross_continuum {n h N H x₀ y₀ : ℕ}
    [MeasurableSpace (OrderedRectBond n h ⊕ OrderedRectSite n h)]
    [MeasurableSingletonClass (OrderedRectBond n h ⊕ OrderedRectSite n h)]
    [MeasurableSpace (OrderedRectBond N H ⊕ OrderedRectSite N H)]
    [MeasurableSingletonClass (OrderedRectBond N H ⊕ OrderedRectSite N H)]
    (hx : x₀+n ≤ N) (hy : y₀+h ≤ H)
    (m : OrderedRectBond n h → Bool) (m' : OrderedRectBond N H → Bool)
    (A B : OrderedRectSite n h → Prop) (A' B' : OrderedRectSite N H → Prop)
    (hA : ∀ x, A x → A' (orderedRectTranslateSites hx hy x))
    (hB : ∀ x, B x → B' (orderedRectTranslateSites hx hy x))
    (hMask : ∀ e, m e = true → m' (orderedRectTranslateBonds hx hy e) = true)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    orderedPlainContinuumNoCross orderedRectBondSrc orderedRectBondDst (fun _ => K) g m' A' B'
      (fun _ => hK) hg.le ≤ orderedPlainContinuumNoCross orderedRectBondSrc orderedRectBondDst
        (fun _ => K) g m A B (fun _ => hK) hg.le :=
  le_of_tendsto_of_tendsto'
    (orderedPlainMeshNoCross_tendsto orderedRectBondSrc orderedRectBondDst (fun _ => K) g m' A' B'
      (fun _ => hK) hg)
    (orderedPlainMeshNoCross_tendsto orderedRectBondSrc orderedRectBondDst (fun _ => K) g m A B
      (fun _ => hK) hg)
    (fun M => orderedFKRectFaceTranslate_noCross_mesh (M:=M) hx hy m m' A B A' B' hA hB hMask K g hK hg)

end TFIMCKG
