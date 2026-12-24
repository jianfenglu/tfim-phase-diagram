module
public import TFIMCKG.OrderedFKMarkedInsertionCount

/-! Exact physical marked FK comparison at one good uniform mesh.
Each real phase is put in its own strictly ordered nonterminal cell;
no a.e. or asymptotic assertion is needed for the equality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedFKUniformPhaseEmbed {L M : ℕ} (t : Fin L→ℝ)
    (hmono : StrictMono (halfOpenCircleCell M∘t))
    (hlast : ∀ i,halfOpenCircleCell M (t i)<Fin.last M) :
    ∃ m : Fin (L+1)→Fin (M+1),StrictMono m ∧ m (Fin.last L)=Fin.last M ∧
      ∀ i : Fin L,m i.castSucc=halfOpenCircleCell M (t i) := by
  let m := Fin.snoc (α := fun _=>Fin (M+1)) (halfOpenCircleCell M∘t) (Fin.last M)
  have hm : StrictMono m := by
    intro i j hij
    induction i using Fin.lastCases with
    | last => exact False.elim ((not_lt_of_ge (Fin.le_last _)) hij)
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [m] using hlast i
      | cast j =>
        simp only [m,Fin.snoc_castSucc]
        exact hmono (by simpa using hij)
  exact ⟨m,hm,by simp [m],fun i=>by simp [m]⟩

theorem orderedFKCircleSampleGridBits_eq_marked_at {I : Type} [Fintype I] [MeasurableSpace I]
    {n L M : ℕ} (z : Fin n→I×ℝ) (t : Fin L→ℝ)
    (hunit : ∀ i,t i∈Set.Ico (0:ℝ) 1)
    (hmark : ∀ j : Fin n,∃ i : Fin L,t i=(z j).2)
    (m : Fin (L+1)→Fin (M+1))
    (hcell : ∀ i : Fin L,m i.castSucc=halfOpenCircleCell M (t i)) :
    circleSampleGridBits z M = meshMarkedBits m
      (circleSampleMarkedBits z (Fin.snoc (α:=fun _=>ℝ) t 1)) := by
  funext c
  apply Bool.eq_iff_iff.mpr
  -- The same literal finite allocation count as for the native graph.
  have hgrid : circleSampleGridBits z M c=true ↔
      ∃ j : Fin n,(z j).1=c.1 ∧ halfOpenCircleCell M (z j).2=c.2 := by
    unfold circleSampleGridBits markAllocationCounts
    rw [decide_eq_true_eq,Finset.card_pos]
    simp [Finset.Nonempty,markedPoissonCircleCell,Prod.ext_iff]
  rw [hgrid]
  unfold meshMarkedBits
  simp only [decide_eq_true_eq,circleSampleMarkedBits]
  constructor
  · rintro ⟨j,hj,hjcell⟩
    obtain ⟨i,hi⟩ := hmark j
    refine ⟨i.castSucc,?_,?_⟩
    · rw [hcell i,hi,hjcell]
    · exact ⟨j,hj,by simpa using hi.symm⟩
  · rintro ⟨i,hi,j,hj,hji⟩
    refine ⟨j,hj,?_⟩
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨l,hl⟩ := hmark j
      have hlt : (z j).2<1 := by rw [←hl]; exact (hunit l).2
      have h1 : (z j).2=1 := by simpa using hji
      linarith
    | cast i =>
      have he : (z j).2=t i := by simpa using hji
      rw [he,←hcell i,hi]

theorem orderedFKCircleGraphTimeIndex_read {V E : Type} [Fintype V] [Fintype E]
    [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ) (q : ℝ) (hq : q∈Q) :
    circleGraphPhases w Q (circleGraphTimeIndex w Q q hq)=q := by
  let o := (circleGraphTimeSet w Q).orderIsoOfFin (k:=(circleGraphTimeSet w Q).card) rfl
  let u : circleGraphTimeSet w Q := ⟨q,Finset.mem_union_left _ hq⟩
  exact congrArg Subtype.val (o.apply_symm_apply u)

theorem orderedFKGraphQueries_eq_marked_at_goodMesh {V E : Type} [Fintype V] [Fintype E]
    [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]
    (s d : E→V) (w : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ) (M : ℕ)
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (hmono : StrictMono (halfOpenCircleCell M∘circleGraphPhases w Q))
    (hlast : ∀ i,halfOpenCircleCell M (circleGraphPhases w Q i)<Fin.last M) :
    graphMeshClusters M s d (graphPoissonSampleOpen w.2 M)=circleGraphMarkedClusters s d Q w ∧
      meshCircleQueries M s d Q (graphPoissonSampleOpen w.2 M)=markedCircleQueries s d Q w := by
  let S := circleGraphTimeSet w Q
  let t := circleGraphPhases w Q
  have hsur : Set.range t=S := S.range_orderEmbOfFin rfl
  have hunit (i : Fin S.card) : t i∈Set.Ico (0:ℝ) 1 := by
    have hi : t i∈S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with h|h
    · exact hQ _ h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ hW j
  have hmark (j : Fin w.1) : ∃ i : Fin S.card,t i=(w.2 j).2 := by
    change (w.2 j).2∈Set.range t
    rw [hsur]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  let t' := Fin.snoc (α:=fun _=>ℝ) t 1
  let bridge := fun e : E×Fin (S.card+1)=>circleSampleMarkedBits w.2 t' (.inl e.1,e.2)
  let death := fun e : V×Fin (S.card+1)=>circleSampleMarkedBits w.2 t' (.inr e.1,e.2)
  obtain ⟨m,hm,hmax,hcell⟩ := orderedFKUniformPhaseEmbed t hmono hlast
  have hgrid := orderedFKCircleSampleGridBits_eq_marked_at w.2 t hunit hmark m hcell
  have he : graphPoissonSampleOpen w.2 M=markedOpen (meshMarkedBits m bridge) (meshMarkedBits m death) := by
    unfold graphPoissonSampleOpen
    rw [hgrid]
    rfl
  have hs : graphFKSrc (M:=M) s=markedSrc (P:=Fin (M+1)) s := by
    funext e
    rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  have hd : graphFKDst (M:=M) d=markedDst d (fun i : Fin (M+1)=>i+1) := by
    funext e
    rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  constructor
  · unfold graphMeshClusters circleGraphMarkedClusters
    rw [←Nat.card_eq_fintype_card,he,hs,hd]
    exact fkUniformMesh_markedClusterCount m hm hmax s d bridge death
  · funext u v
    unfold meshCircleQueries markedCircleQueries circleGraphMarkedConnected
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    let i := circleGraphTimeIndex w Q u.2.1 u.2.2
    let j := circleGraphTimeIndex w Q v.2.1 v.2.2
    have hi : m i.castSucc=halfOpenCircleCell M u.2.1 := by
      rw [hcell i]
      exact congrArg (halfOpenCircleCell M) (orderedFKCircleGraphTimeIndex_read w Q _ u.2.2)
    have hj : m j.castSucc=halfOpenCircleCell M v.2.1 := by
      rw [hcell j]
      exact congrArg (halfOpenCircleCell M) (orderedFKCircleGraphTimeIndex_read w Q _ v.2.2)
    rw [←hi,←hj,he,hs,hd]
    have hphase (k : Fin (S.card+1)) : ((meshMarkedEquiv m hm hmax).symm (m k)).1=k := by
      have h' : (meshMarkedEquiv m hm hmax) ⟨k,Fin.last _⟩=m k := meshMarkedEmbed_last m hm k
      rw [←h',Equiv.symm_apply_apply]
    have h := fkUniformMesh_markedConnected_iff m hm hmax s d bridge death u.1 v.1
      (m i.castSucc) (m j.castSucc)
    rwa [hphase,hphase] at h

end TFIMCKG
