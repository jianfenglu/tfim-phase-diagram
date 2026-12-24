module
public import TFIMCKG.CriticalCenteredFaces
public import TFIMCKG.CriticalSquareEmbedding

/-! Exact inside, exterior, and crossing bonds of the surrounding free square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem freeAdj_comm {L : ℕ} (x y : Site L) :
    adjacent .free x y = adjacent .free y x := by
  have hn : (x ≠ y) ↔ (y ≠ x) := ne_comm
  have h₁ : (x.1 = y.1) ↔ (y.1 = x.1) := eq_comm
  have h₂ : (x.2 = y.2) ↔ (y.2 = x.2) := eq_comm
  have q₁ : (x.1.val+1 = y.1.val ∨ y.1.val+1 = x.1.val) ↔
      (y.1.val+1 = x.1.val ∨ x.1.val+1 = y.1.val) := or_comm
  have q₂ : (x.2.val+1 = y.2.val ∨ y.2.val+1 = x.2.val) ↔
      (y.2.val+1 = x.2.val ∨ x.2.val+1 = y.2.val) := or_comm
  simp only [adjacent, coordinateNeighbor]
  rw [show decide (x ≠ y) = decide (y ≠ x) by simp only [hn],
    show decide (x.1 = y.1) = decide (y.1 = x.1) by simp only [h₁],
    show decide (x.2 = y.2) = decide (y.2 = x.2) by simp only [h₂],
    show decide (x.1.val+1 = y.1.val ∨ y.1.val+1 = x.1.val) =
      decide (y.1.val+1 = x.1.val ∨ x.1.val+1 = y.1.val) by simp only [q₁],
    show decide (x.2.val+1 = y.2.val ∨ y.2.val+1 = x.2.val) =
      decide (y.2.val+1 = x.2.val ∨ x.2.val+1 = y.2.val) by simp only [q₂]]

def criticalExteriorBond {r R : ℕ} (h : r < R) :=
  {e : SpinSpatialBond (2*R+1) .free //
    ∀ z ∈ e.val, ¬∃ x, criticalCenteredEmbedding h x = z}

theorem criticalOuterBond_decompose {r R : ℕ} (h : r < R)
    (b : SpinSpatialBond (2*R+1) .free) :
    (∃ a : SpinSpatialBond (2*r+1) .free,
      a.val.map (criticalCenteredEmbedding h) = b.val) ∨
    (∀ z ∈ b.val, ¬∃ x, criticalCenteredEmbedding h x = z) ∨
    (∃ e : CriticalSquareExit r, b.val =
      {criticalCenteredEmbedding h (criticalExitInner r e),criticalExitOuter h e}) := by
  obtain ⟨⟨u,v⟩, huv, he⟩ := Finset.mem_image.mp b.property
  change ({u,v} : Finset (Site (2*R+1))) = b.val at he
  have adj : adjacent .free u v = true := (Finset.mem_filter.mp huv).2
  by_cases hu : ∃ x, criticalCenteredEmbedding h x = u <;>
    by_cases hv : ∃ x, criticalCenteredEmbedding h x = v
  · obtain ⟨x,rfl⟩ := hu
    obtain ⟨y,rfl⟩ := hv
    rw [criticalCenteredEmbedding_adjacent_iff h] at adj
    have hp : ({x,y} : Finset (Site (2*r+1))) ∈ bonds (2*r+1) .free :=
      Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩,rfl⟩
    refine Or.inl ⟨⟨{x,y},hp⟩, ?_⟩
    simpa only [Finset.map_insert, Finset.map_singleton] using he
  · obtain ⟨x,rfl⟩ := hu
    obtain ⟨e,hx,hv'⟩ := criticalFaces_complete h x v hv adj
    exact Or.inr (Or.inr ⟨e, by simpa only [hx,hv'] using he.symm⟩)
  · obtain ⟨y,rfl⟩ := hv
    rw [freeAdj_comm] at adj
    obtain ⟨e,hy,hu'⟩ := criticalFaces_complete h y u hu adj
    refine Or.inr (Or.inr ⟨e, ?_⟩)
    rw [hy,hu',←he,Finset.pair_comm]
  · refine Or.inr (Or.inl fun z hz => ?_)
    rw [← he] at hz
    rcases Finset.mem_insert.mp hz with hzu | hzv
    · rwa [hzu]
    · rw [Finset.mem_singleton.mp hzv]
      exact hv

/-- Realization of the three summands in the actual unordered spatial edge set. -/
def criticalSplitBondMap {r R : ℕ} (h : r < R) :
    (SpinSpatialBond (2*r+1) .free ⊕ criticalExteriorBond h) ⊕ CriticalSquareExit r →
      SpinSpatialBond (2*R+1) .free
  | .inl (.inl a) => ⟨a.val.map (criticalCenteredEmbedding h), by
    obtain ⟨⟨x,y⟩, hp, he⟩ := Finset.mem_image.mp a.property
    change ({x,y} : Finset (Site (2*r+1))) = a.val at he
    rw [← he,Finset.map_insert,Finset.map_singleton]
    apply Finset.mem_image.mpr
    refine ⟨(criticalCenteredEmbedding h x,criticalCenteredEmbedding h y),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,rfl⟩
    rw [criticalCenteredEmbedding_adjacent_iff h]
    exact (Finset.mem_filter.mp hp).2⟩
  | .inl (.inr a) => a.val
  | .inr e => ⟨{criticalCenteredEmbedding h (criticalExitInner r e),criticalExitOuter h e},
    Finset.mem_image.mpr ⟨(_, _),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,criticalExit_is_adjacent h e⟩,rfl⟩⟩

theorem criticalSplitBondMap_surjective {r R : ℕ} (h : r < R) :
    Function.Surjective (criticalSplitBondMap h) := by
  intro b
  rcases criticalOuterBond_decompose h b with ⟨a,ha⟩|he|⟨f,hf⟩
  · exact ⟨.inl (.inl a),Subtype.ext ha⟩
  · exact ⟨.inl (.inr ⟨b,he⟩),rfl⟩
  · exact ⟨.inr f,Subtype.ext hf.symm⟩

private theorem internal_eq_external_absurd {r R : ℕ} (h : r < R)
    {a : SpinSpatialBond (2*r+1) .free} {b : criticalExteriorBond h}
    (he : a.val.map (criticalCenteredEmbedding h) = b.val.val) : False := by
  have ha : a.val.Nonempty := Finset.card_pos.mp (by rw [card_bond a.property]; decide)
  obtain ⟨x,hx⟩ := ha
  have hm : criticalCenteredEmbedding h x ∈ a.val.map (criticalCenteredEmbedding h) :=
    Finset.mem_map.mpr ⟨x,hx,rfl⟩
  rw [he] at hm
  exact b.property _ hm ⟨x,rfl⟩

private theorem internal_eq_face_absurd {r R : ℕ} (h : r < R)
    {a : SpinSpatialBond (2*r+1) .free} {e : CriticalSquareExit r}
    (he : a.val.map (criticalCenteredEmbedding h) =
      {criticalCenteredEmbedding h (criticalExitInner r e),criticalExitOuter h e}) : False := by
  have hm : criticalExitOuter h e ∈ a.val.map (criticalCenteredEmbedding h) := by rw [he]; simp
  obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hm
  exact criticalExitOuter_outside h e ⟨x,hx⟩

private theorem external_eq_face_absurd {r R : ℕ} (h : r < R)
    {a : criticalExteriorBond h} {e : CriticalSquareExit r}
    (he : a.val.val =
      {criticalCenteredEmbedding h (criticalExitInner r e),criticalExitOuter h e}) : False := by
  have hm : criticalCenteredEmbedding h (criticalExitInner r e) ∈ a.val.val := by rw [he]; simp
  exact a.property _ hm ⟨_,rfl⟩

theorem criticalSplitBondMap_injective {r R : ℕ} (h : r < R) :
    Function.Injective (criticalSplitBondMap h) := by
  intro a b hab
  have he := congrArg Subtype.val hab
  rcases a with (a|a)|a <;> rcases b with (b|b)|b
  · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext
      (Finset.map_injective (criticalCenteredEmbedding h) he))
  · exact (internal_eq_external_absurd h he).elim
  · exact (internal_eq_face_absurd h he).elim
  · exact (internal_eq_external_absurd h he.symm).elim
  · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Subtype.ext he))
  · exact (external_eq_face_absurd h he).elim
  · exact (internal_eq_face_absurd h he.symm).elim
  · exact (external_eq_face_absurd h he.symm).elim
  · change ({criticalCenteredEmbedding h (criticalExitInner r a),criticalExitOuter h a} :
      Finset (Site (2*R+1))) =
      {criticalCenteredEmbedding h (criticalExitInner r b),criticalExitOuter h b} at he
    have hm : criticalExitOuter h a ∈
        ({criticalCenteredEmbedding h (criticalExitInner r b),criticalExitOuter h b} :
          Finset (Site (2*R+1))) := by rw [←he]; simp
    rcases Finset.mem_insert.mp hm with hc | hc
    · exact (criticalExitOuter_outside h a ⟨_,hc.symm⟩).elim
    · exact congrArg Sum.inr (criticalExitOuter_injective h (Finset.mem_singleton.mp hc))

/-- No bonds are removed or duplicated when building the split graph. -/
def criticalSplitBondEquiv {r R : ℕ} (h : r < R) :
    (SpinSpatialBond (2*r+1) .free ⊕ criticalExteriorBond h) ⊕ CriticalSquareExit r ≃
      SpinSpatialBond (2*R+1) .free :=
  Equiv.ofBijective _ ⟨criticalSplitBondMap_injective h,criticalSplitBondMap_surjective h⟩

/-- The endpoints of an exterior edge already lie in the exterior subtype. -/
def criticalExteriorSrc {r R : ℕ} {h : r < R}
    (a : criticalExteriorBond h) : criticalSquareBoxComplement h :=
  ⟨spinSpatialSrc a.val, a.property _ (by
    rw [fkSpatialEdgePair_unordered a.val]
    simp [spinSpatialSrc])⟩

def criticalExteriorDst {r R : ℕ} {h : r < R}
    (a : criticalExteriorBond h) : criticalSquareBoxComplement h :=
  ⟨spinSpatialDst a.val, a.property _ (by
    rw [fkSpatialEdgePair_unordered a.val]
    simp [spinSpatialDst])⟩

def criticalExitExterior {r R : ℕ} (h : r < R)
    (a : CriticalSquareExit r) : criticalSquareBoxComplement h :=
  ⟨criticalExitOuter h a,criticalExitOuter_outside h a⟩

def criticalSplitSiteEquiv {r R : ℕ} (h : r < R) :
    Site (2*r+1) ⊕ criticalSquareBoxComplement h ≃ Site (2*R+1) :=
  embeddingComplementEquiv (criticalCenteredEmbedding h)

/-- The vertex and edge bijections identify the split spatial graph with
the literal surrounding free box, allowing only the orientation of each
unordered edge to change. -/
theorem criticalSplitBond_incidence {r R : ℕ} (h : r < R)
    (e : (SpinSpatialBond (2*r+1) .free ⊕ criticalExteriorBond h) ⊕ CriticalSquareExit r) :
    let f := criticalSplitSiteEquiv h
    let a := f (fkSplitBoundarySrc spinSpatialSrc criticalExteriorSrc (criticalExitInner r) e)
    let b := f (fkSplitBoundaryDst spinSpatialDst criticalExteriorDst (criticalExitExterior h) e)
    let E := criticalSplitBondEquiv h e
    (a = spinSpatialSrc E ∧ b = spinSpatialDst E) ∨
      (a = spinSpatialDst E ∧ b = spinSpatialSrc E) := by
  let f := criticalSplitSiteEquiv h
  let a := f (fkSplitBoundarySrc spinSpatialSrc criticalExteriorSrc (criticalExitInner r) e)
  let b := f (fkSplitBoundaryDst spinSpatialDst criticalExteriorDst (criticalExitExterior h) e)
  let E := criticalSplitBondEquiv h e
  have hE : ({a,b} : Finset (Site (2*R+1))) = E.val := by
    rcases e with (e|e)|e
    · change ({criticalCenteredEmbedding h (spinSpatialSrc e),
        criticalCenteredEmbedding h (spinSpatialDst e)} : Finset _) =
        e.val.map (criticalCenteredEmbedding h)
      conv_rhs => rw [fkSpatialEdgePair_unordered e, Finset.map_insert, Finset.map_singleton]
      rfl
    · change ({spinSpatialSrc e.val,spinSpatialDst e.val} : Finset _) = e.val.val
      exact (fkSpatialEdgePair_unordered e.val).symm
    · rfl
  rw [fkSpatialEdgePair_unordered E] at hE
  have ha : a = spinSpatialSrc E ∨ a = spinSpatialDst E := by
    have hm : a ∈ ({a,b} : Finset (Site (2*R+1))) := by simp
    rw [hE] at hm
    simpa [spinSpatialSrc,spinSpatialDst] using hm
  have hb : b = spinSpatialSrc E ∨ b = spinSpatialDst E := by
    have hm : b ∈ ({a,b} : Finset (Site (2*R+1))) := by simp
    rw [hE] at hm
    simpa [spinSpatialSrc,spinSpatialDst] using hm
  have hn : a ≠ b := by
    intro hab
    have hc := card_bond E.property
    have hq : ({a,b} : Finset (Site (2*R+1))) = E.val := hE.trans
      (fkSpatialEdgePair_unordered E).symm
    rw [← hq] at hc
    simp [hab] at hc
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (hn (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hn (ha.trans hb.symm)).elim

end TFIMCKG
