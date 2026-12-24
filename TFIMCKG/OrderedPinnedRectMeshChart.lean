module
public import TFIMCKG.OrderedPinnedRectGeometry
public import TFIMCKG.OrderedHardPinCollapse

/-! Exact whole-mesh decomposition before fusing the pinned vertices. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

abbrev OrderedPinRectKept (n h M : ℕ) :=
  GhostTrotterEdge (OrderedRectSite n h) (OrderedRectBond n h) (OrderedFieldRowIndex n) M
abbrev OrderedPinRectDrop (n h M : ℕ) :=
  (OrderedPinSideBond h × Fin (M+1)) ⊕ (OrderedPinShellVertex n h × Fin (M+1))
abbrev OrderedPinRectSplitVertex (n h M : ℕ) :=
  (OrderedRectSite n h × Fin (M+1)) ⊕ (OrderedPinShellVertex n h × Fin (M+1))

def orderedPinRectMeshVertices (n h M : ℕ) :
    OrderedPinRectSplitVertex n h M ≃ GraphFKVertex (RectPinVertex n (h+1)) M :=
  (Equiv.sumProdDistrib _ _ _).symm.trans
    (Equiv.prodCongr (orderedPinRectVertices n h) (Equiv.refl _))

def orderedPinMeshShuffle (A B C D E : Type*) : ((A ⊕ B) ⊕ C) ⊕ (D ⊕ E) ≃ ((A ⊕ C) ⊕ D) ⊕ (B ⊕ E) where
  toFun
    | .inl (.inl (.inl a)) => .inl (.inl (.inl a))
    | .inl (.inl (.inr b)) => .inr (.inl b)
    | .inl (.inr c) => .inl (.inl (.inr c))
    | .inr (.inl d) => .inl (.inr d)
    | .inr (.inr e) => .inr (.inr e)
  invFun
    | .inl (.inl (.inl a)) => .inl (.inl (.inl a))
    | .inr (.inl b) => .inl (.inl (.inr b))
    | .inl (.inl (.inr c)) => .inl (.inr c)
    | .inl (.inr d) => .inr (.inl d)
    | .inr (.inr e) => .inr (.inr e)
  left_inv := by rintro (((_|_)|_)|(_|_)) <;> rfl
  right_inv := by rintro (((_|_)|_)|(_|_)) <;> rfl

def orderedPinRectMeshEdges (n h M : ℕ) :
    OrderedPinRectKept n h M ⊕ OrderedPinRectDrop n h M ≃
      GraphFKEdge (RectPinVertex n (h+1)) (RectPinEdge n (h+1)) M :=
  let T := Fin (M+1)
  (orderedPinMeshShuffle _ _ _ _ _).trans
    (Equiv.sumCongr (((Equiv.sumCongr (Equiv.sumProdDistrib _ _ T).symm (Equiv.refl _)).trans
      (Equiv.sumProdDistrib _ _ T).symm).trans
      (Equiv.prodCongr (orderedPinRectBonds n h) (Equiv.refl T)))
      ((Equiv.sumProdDistrib _ _ T).symm.trans
        (Equiv.prodCongr (orderedPinRectVertices n h) (Equiv.refl T))))

def orderedPinRectMeshSrc (n h M : ℕ) : OrderedPinRectKept n h M ⊕ OrderedPinRectDrop n h M →
    OrderedPinRectSplitVertex n h M :=
  (orderedPinRectMeshVertices n h M).symm ∘
    graphFKSrc rectPinSrc ∘ orderedPinRectMeshEdges n h M

def orderedPinRectMeshDst (n h M : ℕ) : OrderedPinRectKept n h M ⊕ OrderedPinRectDrop n h M →
    OrderedPinRectSplitVertex n h M :=
  (orderedPinRectMeshVertices n h M).symm ∘
    graphFKDst rectPinDst ∘ orderedPinRectMeshEdges n h M

theorem orderedPinRectMeshVertex_pins (n h M : ℕ) (z : OrderedPinRectSplitVertex n h M) :
    (orderedPinRectMeshVertices n h M z ∈ graphPinColumns M (rectPinBottom n (h+1)) ∨
      orderedPinRectMeshVertices n h M z ∈ graphPinColumns M (rectPinPositive n (h+1))) ↔
    z ∈ orderedRightPins _ _ := by
  rcases z with ⟨x,t⟩|⟨x,t⟩
  · change ((orderedPinRectVertices n h (.inl x),t) ∈ _ ∨ (orderedPinRectVertices n h (.inl x),t) ∈ _) ↔
      (Sum.inl (x,t) : OrderedPinRectSplitVertex n h M) ∈ _
    simp [graphPinColumns,orderedRightPins,orderedPinRectVertices_plus]
  · change ((orderedPinRectVertices n h (.inr x),t) ∈ _ ∨ (orderedPinRectVertices n h (.inr x),t) ∈ _) ↔
      (Sum.inr (x,t) : OrderedPinRectSplitVertex n h M) ∈ _
    simp [graphPinColumns,orderedRightPins,orderedPinRectVertices_plus]

def orderedPinRectDropStrength (h n M : ℕ) (g : ℝ) : OrderedPinRectDrop n h M → ℝ
  | .inl _ => 0
  | .inr _ => trotterTemporalIsing (g / ((M+1 : ℕ) : ℝ))

theorem orderedPinRectMeshStrength_eq (n h M : ℕ) (K g : ℝ)
    (e : OrderedPinRectKept n h M ⊕ OrderedPinRectDrop n h M) :
    graphFKCoupling M (rectCutCouplings n (h+1) K) g (orderedPinRectMeshEdges n h M e) =
      Sum.elim (ghostTrotterStrength M (fun _ => K) g (fun _ => K)) (orderedPinRectDropStrength h n M g) e := by
  rcases e with ((⟨e,i⟩|⟨e,i⟩)|⟨e,i⟩)|(⟨p,i⟩|⟨p,i⟩)
  · rfl
  · rfl
  · change K / ((M+1:ℕ):ℝ) = K / ((M:ℝ)+1)
    norm_cast
  · change 0 / ((M+1:ℕ):ℝ) = 0
    exact zero_div _
  · rfl

theorem orderedPinRectMeshDrop (n h M : ℕ) (g : ℝ) (e : OrderedPinRectDrop n h M) :
    orderedPinRectDropStrength h n M g e = 0 ∨
      ∃ p q : OrderedPinShellVertex n h × Fin (M+1),
        orderedPinRectMeshSrc n h M (.inr e) = .inr p ∧
        orderedPinRectMeshDst n h M (.inr e) = .inr q := by
  rcases e with ⟨e,i⟩|⟨e,i⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨(e,i),(e,i+1),?_,?_⟩
    · change (orderedPinRectMeshVertices n h M).symm
        ((orderedPinRectMeshVertices n h M) (.inr (e,i))) = _
      exact Equiv.symm_apply_apply _ _
    · change (orderedPinRectMeshVertices n h M).symm
        ((orderedPinRectMeshVertices n h M) (.inr (e,i+1))) = _
      exact Equiv.symm_apply_apply _ _

theorem orderedPinRectMeshCollapsedIncidence (n h M : ℕ) :
    orderedIncidenceIso (Equiv.refl _) (Equiv.refl (OrderedPinRectKept n h M))
      (orderedRightPinCollapse _ _ ∘ orderedPinRectMeshSrc n h M ∘ Sum.inl)
      (orderedRightPinCollapse _ _ ∘ orderedPinRectMeshDst n h M ∘ Sum.inl)
      (ghostTrotterSrc orderedRectBondSrc (orderedPinRectRow n h))
      (ghostTrotterDst orderedRectBondDst) := by
  intro e
  let f := orderedPinRectMeshVertices n h M
  let p := orderedRightPinCollapse (OrderedRectSite n h × Fin (M+1))
    (OrderedPinShellVertex n h × Fin (M+1))
  rcases e with (⟨e,i⟩|⟨e,i⟩)|⟨⟨b,c⟩,i⟩
  · have he := orderedPinRectBonds_inner_incidence n h e
    refine Or.inl ⟨?_,?_⟩
    · change p (f.symm (rectPinSrc (orderedPinRectBonds n h (.inl (.inl e))),i)) =
        p (.inl (orderedRectBondSrc e,i))
      rw [← he.1]
      exact congrArg p (Equiv.symm_apply_apply f (.inl (orderedRectBondSrc e,i)))
    · change p (f.symm (rectPinDst (orderedPinRectBonds n h (.inl (.inl e))),i)) =
        p (.inl (orderedRectBondDst e,i))
      rw [← he.2]
      exact congrArg p (Equiv.symm_apply_apply f (.inl (orderedRectBondDst e,i)))
  · refine Or.inl ⟨?_,?_⟩
    · change p (f.symm (f (.inl (e,i)))) = p (.inl (e,i))
      rw [Equiv.symm_apply_apply]
    · change p (f.symm (f (.inl (e,i+1)))) = p (.inl (e,i+1))
      rw [Equiv.symm_apply_apply]
  · cases b
    · refine Or.inr ⟨?_,?_⟩
      · change p (f.symm (f (.inr (.inl (c,false),i)))) = p (.inr (.inl (c,false),i))
        rw [Equiv.symm_apply_apply]
      · change p (f.symm (f (.inl (orderedPinRectRow n h (false,c),i)))) =
          p (.inl (orderedPinRectRow n h (false,c),i))
        rw [Equiv.symm_apply_apply]
    · refine Or.inl ⟨?_,?_⟩
      · change p (f.symm (f (.inl (orderedPinRectRow n h (true,c),i)))) =
          p (.inl (orderedPinRectRow n h (true,c),i))
        rw [Equiv.symm_apply_apply]
      · change p (f.symm (f (.inr (.inl (c,true),i)))) = p (.inr (.inl (c,true),i))
        rw [Equiv.symm_apply_apply]

end TFIMCKG
