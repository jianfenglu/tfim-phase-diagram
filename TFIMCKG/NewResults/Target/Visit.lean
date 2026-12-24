module

public import TFIMCKG.NewResults.Target.Reach

/-!
# Contacts without exposing flags on the opposite target

Appendix J.7.5, L5269. Switch off the flags on all rods in the
projection of the second target. On nonconnection this retains the
entire first target cluster. Its set of opposite contacts can thus
be inspected without reading a single flag on that projection.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R E : Type} {M : ℕ} (s d : E → R)
  (X Y : Set (GraphFKVertex R M)) (U : GraphFKEdge R E M → Bool) (φ : R → Bool)

abbrev targetGraph :=
  U ⊔ saturated (targetRods X ∪ targetRods Y) φ

theorem targetGraph_comm : targetGraph X Y U φ = targetGraph Y X U φ := by
  unfold targetGraph
  rw [Set.union_comm]

theorem targetGraph_sub :
    U ⊔ saturated (targetRods X \ targetRods Y) φ ≤ targetGraph X Y U φ := by
  apply sup_le_sup_left
  rintro (e|⟨a,t⟩)
  · exact le_rfl
  refine Bool.le_iff_imp.mpr fun he => (saturated_inr _ _ _ _).mpr ?_
  have h := (saturated_inr _ _ _ _).mp he
  exact ⟨Or.inl h.1.1,h.2⟩

theorem targetGraph_cases {e} (h : targetGraph X Y U φ e = true) :
    U e = true ∨ ∃ a t, e = .inr (a,t) ∧
      (a ∈ targetRods X ∨ a ∈ targetRods Y) ∧ φ a = true := by
  rcases Bool.or_eq_true _ _ |>.mp h with he|he
  · exact Or.inl he
  right
  rcases e with e|⟨a,t⟩
  · cases he
  exact ⟨a,t,rfl,(saturated_inr _ _ _ _).mp he⟩

variable [Fintype R]

/-- Visits to the second projection with its own flags all off. -/
def targetVisits : Finset R :=
  univ.filter fun a => a ∈ targetRods Y ∧ ∃ i,
    reachesPort (graphFKSrc s) (graphFKDst d) X (U ⊔ saturated (targetRods X \ targetRods Y) φ) (a,i)

theorem targetVisits_subset (a : R) (ha : a ∈ targetVisits s d X Y U φ) : a ∈ targetRods Y :=
  (mem_filter.mp ha).2.1

theorem targetVisits_congr (ψ : R → Bool) (h : ∀ x, x ∉ targetRods Y → φ x = ψ x) :
    targetVisits s d X Y U φ = targetVisits s d X Y U ψ := by
  have he : (saturated (targetRods X \ targetRods Y) φ : GraphFKEdge R E M → Bool) =
      saturated (targetRods X \ targetRods Y) ψ := by
    funext e
    rcases e with e|⟨a,t⟩
    · rfl
    by_cases ha : a ∈ targetRods X \ targetRods Y
    · simp [saturated,ha,h a ha.2]
    simp [saturated,ha]
  unfold targetVisits
  rw [he]

variable {s d X Y U φ}

theorem targetVisits_off
    (hf : ¬ PortConnection (graphFKSrc s) (graphFKDst d) X Y (targetGraph X Y U φ))
    (a : R) (ha : a ∈ targetVisits s d X Y U φ) : φ a = false := by
  obtain ⟨ha',i,u,hu,hc⟩ := (mem_filter.mp ha).2
  by_contra! hb
  have ht := targetRods.reach_of_flag (U := U) s d ha'
    (show a ∈ targetRods X ∪ targetRods Y from Or.inr ha') (Bool.eq_true_of_not_eq_false hb) i
  obtain ⟨v,hv,hv'⟩ := ht
  have h := fkIntrinsicConnected_mono (targetGraph_sub X Y U φ) hc
  exact hf ⟨u,hu,v,hv,.trans _ _ _ (.symm _ _ h) hv'⟩

theorem mem_targetVisits
    (hf : ¬ PortConnection (graphFKSrc s) (graphFKDst d) X Y (targetGraph X Y U φ))
    {a : R} (ha : a ∈ targetRods Y) {i : Fin (M+1)}
    (h : reachesPort (graphFKSrc s) (graphFKDst d) X (targetGraph X Y U φ) (a,i)) :
    a ∈ targetVisits s d X Y U φ := by
  obtain ⟨u,hu,hc⟩ := h
  refine mem_filter.mpr ⟨mem_univ a,ha,i,u,hu,fkIntrinsicConnected_retain hc ?_⟩
  intro e he ht
  rcases targetGraph_cases X Y U φ he with ho|⟨b,t,rfl,hb,hφ⟩
  · exact Bool.le_iff_imp.mp ((le_sup_left : U ≤ U ⊔ saturated (targetRods X \ targetRods Y) φ) _) ho
  by_cases hy : b ∈ targetRods Y
  · obtain ⟨v,hv,hv'⟩ := targetRods.reach_of_flag (U := U) (S := targetRods X ∪ targetRods Y) s d hy hb hφ t
    exact (hf ⟨u,hu,v,hv,.trans _ _ _ (.symm _ _ hc) (.trans _ _ _ ht hv')⟩).elim
  refine Bool.le_iff_imp.mp ((le_sup_right : saturated (targetRods X \ targetRods Y) φ ≤
    U ⊔ saturated (targetRods X \ targetRods Y) φ) _) ((saturated_inr _ _ _ _).mpr
    ⟨⟨hb.resolve_right hy,hy⟩,hφ⟩)

/-- Except at the two sets of opposite contacts, a projected pair
in the final graph was already connected in the unflagged base. -/
theorem projectedPair.retain
    (hf : ¬ PortConnection (graphFKSrc s) (graphFKDst d) X Y (targetGraph X Y U φ))
    {a b : R} (h : projectedPair s d X Y (targetGraph X Y U φ) a b)
    (ha : a ∉ targetVisits s d Y X U φ) (hb : b ∉ targetVisits s d X Y U φ) :
    projectedPair s d X Y U a b := by
  obtain ⟨hx,hy,i,j,hc⟩ := h
  refine ⟨hx,hy,i,j,fkIntrinsicConnected_retain hc ?_⟩
  intro e he ht
  rcases targetGraph_cases X Y U φ he with ho|⟨r,t,rfl,hr,hφ⟩
  · exact ho
  exfalso
  rcases hr with hr|hr
  · have hq := targetRods.reach_of_flag (U := U) (S := targetRods X ∪ targetRods Y)
      s d hr (Or.inl hr) hφ t
    exact hb (mem_targetVisits hf hy (hq.pre (.trans _ _ _ (.symm _ _ hc) ht)))
  have hq := targetRods.reach_of_flag (U := U) (S := targetRods X ∪ targetRods Y)
    s d hr (Or.inr hr) hφ t
  have hg : ¬ PortConnection (graphFKSrc s) (graphFKDst d) Y X (targetGraph Y X U φ) := by
    rw [targetGraph_comm]
    exact fun h => hf h.flip
  have ht' := hq.pre ht
  change reachesPort _ _ Y (targetGraph X Y U φ) _ at ht'
  rw [targetGraph_comm] at ht'
  exact ha (mem_targetVisits hg hx ht')

theorem pairBudget.retain
    (hf : ¬ PortConnection (graphFKSrc s) (graphFKDst d) X Y (targetGraph X Y U φ))
    {m : ℕ} (h : pairBudget s d X Y (targetGraph X Y U φ) (6*m))
    (hx : (targetVisits s d X Y U φ).card < m) (hy : (targetVisits s d Y X U φ).card < m) :
    pairBudget s d X Y U (4*m) := by
  intro D hD
  let B := targetVisits s d X Y U φ
  let A := targetVisits s d Y X U φ
  have he : (D ∪ B ∪ A).card < 6*m := by
    have hb : B.card < m := hx
    have ha : A.card < m := hy
    have := card_union_le D B
    have := card_union_le (D ∪ B) A
    omega
  obtain ⟨a,b,hp,ha,hb⟩ := h _ he
  simp only [mem_union,not_or] at ha hb
  exact ⟨a,b,hp.retain hf ha.2 hb.1.2,ha.1.1,hb.1.1⟩

end TFIMCKG
