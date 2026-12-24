module
public import TFIMCKG.OrderedRectExterior
public import TFIMCKG.OrderedBoundaryQuotient
public import TFIMCKG.FiniteFKCorrelation

/-! Formal reindexing API for local exterior comparisons, retaining the
actual normalized connection mean and the full supported boundary. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
variable {V W I O T : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype O] [Fintype T]

/-- A genuine vertex bijection of the inner graph preserves the actual
normalized FK one-event mean. No boundary-condition premise is hidden. -/
theorem fkFreeConnection_vertex_equiv (e : V ≃ W)
    (src dst : I → V) (J : I → ℝ) (x y : V) :
    fkFreeAverage src dst J (fun a => if fkIntrinsicConnected src dst a x y then 1 else 0) =
    fkFreeAverage (e ∘ src) (e ∘ dst) J (fun a =>
      if fkIntrinsicConnected (e ∘ src) (e ∘ dst) a (e x) (e y) then 1 else 0) := by
  rw [← fkFreeSpin_twoPoint_eq_connection,← fkFreeSpin_twoPoint_eq_connection]
  let F := Equiv.arrowCongr e (Equiv.refl Bool)
  have hd (a : V → Bool) (v : V) : F a (e v) = a v := by
    simp [F,Equiv.arrowCongr]
  have hW (a : V → Bool) : fkSpinWeight src dst J a = fkSpinWeight (e ∘ src) (e ∘ dst) J (F a) := by
    unfold fkSpinWeight
    apply Finset.prod_congr rfl
    intro t _
    simp only [Function.comp_apply,hd]
  congr 1
  · exact Fintype.sum_equiv F _ _ (fun a => by simp [hW a,hd])
  · exact Fintype.sum_equiv F _ _ hW

private theorem orderedLocalSlice_positive (s d : I ⊕ O → V) (J : I ⊕ O → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (b : O → Bool) (hb : b ≤ fkMaxExterior J) :
    0 < finiteSlicePartition (fkBoundarySliceWeight s d J) b := by
  let q : I → Bool := fun _ => false
  have hp : 0 < fkBoundarySliceWeight s d J (q,b) := by
    unfold fkBoundarySliceWeight fkFreeBondMarginal
    rw [fkFreeBondWeight_eq_two_pow_clusters]
    refine mul_pos (by positivity) ?_
    unfold fkBondWeight
    apply Finset.prod_pos
    rintro (e|e) _
    · exact Real.exp_pos _
    · change 0 < (if b e then 1-Real.exp (-2*J (.inr e)) else Real.exp (-2*J (.inr e)))
      by_cases he : b e = true
      · rw [ite_eq_left he, sub_pos, ← Real.exp_zero, Real.exp_lt_exp]
        have hp := hb e
        rw [he] at hp
        have hw : (fkMaxExterior J) e = true := by
          cases hh : fkMaxExterior J e
          · rw [hh] at hp
            exact False.elim ((by decide : ¬ (true ≤ false)) hp)
          · rfl
        have hi : 0 < J (.inr e) := by simpa [fkMaxExterior] using hw
        linarith
      · exact by simpa [he] using Real.exp_pos (-2*J (.inr e))
  unfold finiteSlicePartition
  exact hp.trans_le (Finset.single_le_sum (f := fun a => fkBoundarySliceWeight s d J (a,b))
    (fun _ _ => fkFreeBondMarginal_nonneg s d J hJ _) (Finset.mem_univ q))

omit [Fintype T] in
/-- Identifying all and only the actual open exterior components
produces the exact conditional inner FK law after any physical
relabeling of the quotient vertices. -/
theorem fkLocalConnectionMean_eq_exterior_collapse
    (e : I ⊕ O ≃ T) (s d : T → V) (J : T → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : O → Bool) (hb : b ≤ fkMaxExterior (J ∘ e))
    (p : V → W) (hp : Function.Surjective p)
    (hExact : ∀ x y, fkIntrinsicConnected (s ∘ e ∘ Sum.inr) (d ∘ e ∘ Sum.inr) b x y ↔ p x = p y)
    (x y : V) :
    fkLocalConnectionMean e s d J x y b =
      fkFreeAverage (p ∘ s ∘ e ∘ Sum.inl) (p ∘ d ∘ e ∘ Sum.inl) (J ∘ e ∘ Sum.inl)
        (fun a => if fkIntrinsicConnected (p ∘ s ∘ e ∘ Sum.inl) (p ∘ d ∘ e ∘ Sum.inl) a
          (p x) (p y) then 1 else 0) := by
  let s' := s ∘ e
  let d' := d ∘ e
  let J' := J ∘ e
  let C := FKBoundaryWiredVertex s' d' b
  let f : C → W := Quotient.lift p (fun x y hh => (hExact x y).mp hh)
  have hinj : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro hh
        exact Quotient.sound ((hExact a b).mpr hh)
  have hsur : Function.Surjective f := by
    intro w
    obtain ⟨x,hx⟩ := hp w
    exact ⟨Quotient.mk _ x,hx⟩
  let φ := Equiv.ofBijective f ⟨hinj,hsur⟩
  have hpos := orderedLocalSlice_positive s' d' J' (fun e => hJ _) b hb
  have hW := fkBoundarySliceMean_eq_wired s' d' J' b hpos x y
  dsimp only at hW
  change fkLocalConnectionMean e s d J x y b = _
  rw [show fkLocalConnectionMean e s d J x y b = _ from hW]
  exact fkFreeConnection_vertex_equiv φ (fkBoundaryWiredSrc s' d' b)
    (fkBoundaryWiredDst s' d' b) (J' ∘ Sum.inl)
    (fkBoundaryWiredSite s' d' b x) (fkBoundaryWiredSite s' d' b y)

omit [Fintype V] in
def orderedExteriorGhostProjection (outside : V → Prop) (x : V) :
    {z : V // ¬outside z} ⊕ Unit :=
  if h : outside x then .inr () else .inl ⟨x,h⟩

omit [Fintype V] [Fintype O] in
theorem orderedExteriorGhostProjection_exact (s d : O → V) (a : O → Bool)
    (outside : V → Prop) (ghost : V)
    (hEdge : ∀ e, a e = true → outside (s e) ∧ outside (d e))
    (hWire : ∀ x, outside x → fkIntrinsicConnected s d a x ghost) (x y : V) :
    fkIntrinsicConnected s d a x y ↔
      orderedExteriorGhostProjection outside x = orderedExteriorGhostProjection outside y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | rel x y h =>
      obtain ⟨e,he,rfl,rfl⟩ := h
      exact by simp [orderedExteriorGhostProjection,(hEdge e he).1,(hEdge e he).2]
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    by_cases hx : outside x <;> by_cases hy : outside y
    · exact Relation.EqvGen.trans _ _ _ (hWire x hx) (Relation.EqvGen.symm _ _ (hWire y hy))
    · simp [orderedExteriorGhostProjection,hx,hy] at h
    · simp [orderedExteriorGhostProjection,hx,hy] at h
    · have hh : (⟨x,hx⟩ : {z : V // ¬outside z}) = ⟨y,hy⟩ := by
        simpa only [orderedExteriorGhostProjection,dite_eq_right hx,dite_eq_right hy,Sum.inl.injEq] using h
      have he := congrArg Subtype.val hh
      change x = y at he
      subst y
      exact Relation.EqvGen.refl _

omit [Fintype V] in
theorem orderedExteriorGhostProjection_surjective (outside : V → Prop) (ghost : V)
    (hg : outside ghost) : Function.Surjective (orderedExteriorGhostProjection outside) := by
  rintro (⟨x,hx⟩|⟨⟩)
  · exact ⟨x,by simp [orderedExteriorGhostProjection,hx]⟩
  · exact ⟨ghost,by simp [orderedExteriorGhostProjection,hg]⟩

omit [Fintype T] in
/-- When supported exterior bonds wire to the permanent ghost and
touch no inner vertex, maximal support really gives the inner graph
with one plus ghost; the equality holds for normalized FK means. -/
theorem fkLocalConnectionMean_eq_supported_ghostGraph
    (e : I ⊕ O ≃ T) (s d : T → V) (J : T → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (outside : V → Prop) (ghost : V) (hg : outside ghost)
    (hEdge : ∀ a : O, 0 < J (e (.inr a)) → outside (s (e (.inr a))) ∧ outside (d (e (.inr a))))
    (hWire : ∀ x, outside x →
      fkIntrinsicConnected (s ∘ e ∘ Sum.inr) (d ∘ e ∘ Sum.inr)
        (fkMaxExterior (J ∘ e)) x ghost)
    (x y : V) :
    let p := orderedExteriorGhostProjection outside
    fkLocalConnectionMean e s d J x y (fkMaxExterior (J ∘ e)) =
      fkFreeAverage (p ∘ s ∘ e ∘ Sum.inl) (p ∘ d ∘ e ∘ Sum.inl) (J ∘ e ∘ Sum.inl)
        (fun a => if fkIntrinsicConnected (p ∘ s ∘ e ∘ Sum.inl) (p ∘ d ∘ e ∘ Sum.inl) a
          (p x) (p y) then 1 else 0) := by
  apply fkLocalConnectionMean_eq_exterior_collapse e s d J hJ _ le_rfl
    (orderedExteriorGhostProjection outside) (orderedExteriorGhostProjection_surjective outside ghost hg)
  exact orderedExteriorGhostProjection_exact _ _ _ outside ghost
    (fun a ha => hEdge a (of_decide_eq_true ha)) hWire

omit [Fintype T] in
/-- At the all-closed extremum there are no exterior identifications.
This is the precise graph to which free leaf removal applies. -/
theorem fkLocalConnectionMean_eq_closed_exterior_graph
    (e : I ⊕ O ≃ T) (s d : T → V) (J : T → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (x y : V) :
    fkLocalConnectionMean e s d J x y (fun _ => false) =
      fkFreeAverage (s ∘ e ∘ Sum.inl) (d ∘ e ∘ Sum.inl) (J ∘ e ∘ Sum.inl)
        (fun a => if fkIntrinsicConnected (s ∘ e ∘ Sum.inl) (d ∘ e ∘ Sum.inl) a x y then 1 else 0) := by
  apply fkLocalConnectionMean_eq_exterior_collapse e s d J hJ _ (fun _ => Bool.false_le _)
    (@id V) Function.surjective_id
  intro x y
  constructor
  · intro h
    induction h with
    | refl => rfl
    | rel x y h => obtain ⟨_,he,_⟩ := h; contradiction
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    change x = y at h
    subst y
    exact Relation.EqvGen.refl _

end TFIMCKG
