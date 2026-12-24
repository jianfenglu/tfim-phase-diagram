module
public import TFIMCKG.CriticalBornDomain

/-! Literal origin-corner embedding of a free physical square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def embeddingComplementEquiv {A B : Type*} (f : A ↪ B) :
    A ⊕ {b : B // ¬ ∃ a, f a = b} ≃ B where
  toFun := Sum.elim f Subtype.val
  invFun b := if h : ∃ a, f a = b then .inl h.choose else .inr ⟨b,h⟩
  left_inv := by
    intro x
    cases x with
    | inl a =>
      let h : ∃ z, f z = f a := ⟨a,rfl⟩
      change (if he : ∃ z, f z = f a then
        (Sum.inl he.choose : A ⊕ {b : B // ¬ ∃ z, f z = b}) else
        Sum.inr ⟨f a,he⟩) = Sum.inl a
      rw [dite_eq_left h]
      exact congrArg Sum.inl (f.injective h.choose_spec)
    | inr b =>
      change (if he : ∃ z, f z = b.1 then
        (Sum.inl he.choose : A ⊕ {b : B // ¬ ∃ z, f z = b}) else
        Sum.inr ⟨b.1,he⟩) = Sum.inr b
      rw [dite_eq_right b.2]
  right_inv := by
    intro b
    dsimp
    split_ifs with h
    · exact h.choose_spec
    · rfl

def upperSquareSiteEmbedding {L N : ℕ} (h : L ≤ N) : Site L ↪ Site N where
  toFun x := (Fin.castLE h x.1, Fin.castLE h x.2)
  inj' := by
    intro x y he
    apply Prod.ext
    · exact Fin.ext (congrArg (fun z : Site N => z.1.val) he)
    · exact Fin.ext (congrArg (fun z : Site N => z.2.val) he)

private theorem castSquareNeighbor {L N : ℕ} (h : L ≤ N) (b : Boundary) (x y : Fin L)
    (hxy : coordinateNeighbor .free x y = true) :
    coordinateNeighbor b (Fin.castLE h x) (Fin.castLE h y) = true := by
  have hd : x.val + 1 = y.val ∨ y.val + 1 = x.val := of_decide_eq_true hxy
  cases b with
  | free => exact decide_eq_true hd
  | periodic =>
    apply decide_eq_true
    change (x.val + 1) % N = y.val ∨ (y.val + 1) % N = x.val
    rcases hd with hh | hh
    · left
      rw [hh, Nat.mod_eq_of_lt (y.isLt.trans_le h)]
    · right
      rw [hh, Nat.mod_eq_of_lt (x.isLt.trans_le h)]

private theorem castSquareAdjacent {L N : ℕ} (h : L ≤ N) (b : Boundary) (x y : Site L)
    (hxy : adjacent .free x y = true) :
    adjacent b (upperSquareSiteEmbedding h x) (upperSquareSiteEmbedding h y) = true := by
  simp only [adjacent, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hxy ⊢
  refine ⟨fun hh => hxy.1 ((upperSquareSiteEmbedding h).injective hh), ?_⟩
  rcases hxy.2 with ⟨he,hn⟩ | ⟨he,hn⟩
  · exact Or.inl ⟨congrArg (Fin.castLE h) he, castSquareNeighbor h b _ _ hn⟩
  · exact Or.inr ⟨congrArg (Fin.castLE h) he, castSquareNeighbor h b _ _ hn⟩

def upperSquareBondEmbedding {L N : ℕ} (h : L ≤ N) (b : Boundary) :
    SpinSpatialBond L .free ↪ SpinSpatialBond N b where
  toFun e := ⟨e.1.map (upperSquareSiteEmbedding h), by
    obtain ⟨⟨x,y⟩,hp,he⟩ := Finset.mem_image.mp e.2
    change {x,y} = e.1 at he
    rw [← he,Finset.map_insert,Finset.map_singleton]
    apply Finset.mem_image.mpr
    exact ⟨(upperSquareSiteEmbedding h x,upperSquareSiteEmbedding h y),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, castSquareAdjacent h b x y (Finset.mem_filter.mp hp).2⟩,
      rfl⟩⟩
  inj' := by
    intro x y hxy
    apply Subtype.ext
    exact (Finset.map_injective (upperSquareSiteEmbedding h)) (congrArg Subtype.val hxy)

theorem upperSquareEdgeIncidence {L N : ℕ} (h : L ≤ N) (b : Boundary)
    (e : SpinSpatialBond L .free) :
    let v := upperSquareSiteEmbedding h
    let f := upperSquareBondEmbedding h b
    (v (spinSpatialSrc e) = spinSpatialSrc (f e) ∧ v (spinSpatialDst e) = spinSpatialDst (f e)) ∨
    (v (spinSpatialSrc e) = spinSpatialDst (f e) ∧ v (spinSpatialDst e) = spinSpatialSrc (f e)) := by
  let v := upperSquareSiteEmbedding h
  let f := upperSquareBondEmbedding h b
  have hs : ({v (spinSpatialSrc e),v (spinSpatialDst e)} : Finset (Site N)) =
      {spinSpatialSrc (f e),spinSpatialDst (f e)} := by
    have hh := fkSpatialEdgePair_unordered (f e)
    change e.1.map v = _ at hh
    rw [fkSpatialEdgePair_unordered e, Finset.map_insert, Finset.map_singleton] at hh
    exact hh
  have hx : v (spinSpatialSrc e) = spinSpatialSrc (f e) ∨ v (spinSpatialSrc e) = spinSpatialDst (f e) := by
    have hm : v (spinSpatialSrc e) ∈ ({v (spinSpatialSrc e),v (spinSpatialDst e)} : Finset (Site N)) := by simp
    rw [hs] at hm
    simpa using hm
  have hy : v (spinSpatialDst e) = spinSpatialSrc (f e) ∨ v (spinSpatialDst e) = spinSpatialDst (f e) := by
    have hm : v (spinSpatialDst e) ∈ ({v (spinSpatialSrc e),v (spinSpatialDst e)} : Finset (Site N)) := by simp
    rw [hs] at hm
    simpa using hm
  have hne : v (spinSpatialSrc e) ≠ v (spinSpatialDst e) := by
    intro he
    have hc := card_bond e.2
    rw [fkSpatialEdgePair_unordered e] at hc
    have hr : (fkSpatialEdgePair e).1 = (fkSpatialEdgePair e).2 := v.injective he
    simp [hr] at hc
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact (hne (hx.trans hy.symm)).elim
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hx,hy⟩
  · exact (hne (hx.trans hy.symm)).elim

theorem criticalBornCorrelation_le_upperSquare {L N : ℕ} (h : L ≤ N) (b : Boundary)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) :
    criticalBornCorrelation L .free K g x y ≤
      criticalBornCorrelation N b K g (upperSquareSiteEmbedding h x) (upperSquareSiteEmbedding h y) := by
  let v := upperSquareSiteEmbedding h
  let e := upperSquareBondEmbedding h b
  exact criticalBornCorrelation_le_of_bandGraph (embeddingComplementEquiv v) (embeddingComplementEquiv e)
    (upperSquareEdgeIncidence h b) K g hK hg x y
end TFIMCKG
