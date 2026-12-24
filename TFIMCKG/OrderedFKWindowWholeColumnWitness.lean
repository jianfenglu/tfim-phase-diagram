module
public import TFIMCKG.OrderedFKWindowPointColumnStable

/-! A successful whole-column hit has an actual timed point witness.
The final mesh sentinel at t=1 is not a physical observation; its
outgoing arc has no mark and returns to the first physical phase. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology

variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)]

private theorem orderedWhole_finLast_next (n : ℕ) :
    (Fin.last n+1 : Fin (n+1))=0 := by
  apply Fin.ext
  simp only [Fin.val_add,Fin.val_last,Fin.val_zero]
  by_cases h : n=0
  · subst n
    decide
  · have h1 : (1:Fin (n+1)).val=1 := by
      change 1%(n+1)=1
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1,Nat.mod_self]

omit [MeasurableSingletonClass (E⊕V)] in
theorem orderedFKWindowPointColumn_circle_timedWitness
    (s d : E→V) (P : Set V) (w : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ)
    (x : CircleGraphQuery V Q)
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (h : orderedFKWindowPointColumnCircle s d P Q x w) :
    ∃ y∈P,∃ u∈Set.Ico (0:ℝ) 1,
      orderedFKDyadicCodeEventuallyConnected s d
        (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) x.1 y x.2.val u := by
  let S := circleGraphTimeSet w Q
  let t := circleGraphPhases w Q
  have hsur : Set.range t=S := S.range_orderEmbOfFin rfl
  have hunit (i : Fin S.card) : t i∈Set.Ico (0:ℝ) 1 := by
    have hi : t i∈S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with hi|hi
    · exact hQ _ hi
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
      exact hj ▸ hW j
  have hmark (j : Fin w.1) : (w.2 j).2∈Set.range t := by
    rw [hsur]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  let i := circleGraphTimeIndex w Q x.2.val x.2.property
  have hi : t i=x.2.val := by
    let o := S.orderIsoOfFin (k:=S.card) rfl
    let u : S := ⟨x.2.val,Finset.mem_union_left _ x.2.property⟩
    exact congrArg Subtype.val (o.apply_symm_apply u)
  have hPos : 0<S.card := (Nat.zero_le i.val).trans_lt i.isLt
  let t' := Fin.snoc (α:=fun _=>ℝ) t 1
  let u := markedSrc (P:=Fin (S.card+1)) s
  let v := markedDst d (fun j : Fin (S.card+1)=>j+1)
  let a := graphPoissonMarkedOpen w.2 t'
  have hHit : orderedFKHitsPin u v a (Prod.fst ⁻¹' P) (x.1,i.castSucc) :=
    of_decide_eq_true h
  obtain ⟨⟨y,j⟩,hy,H⟩ := hHit
  have hLift : ∃ l : Fin S.card,fkIntrinsicConnected u v a (x.1,i.castSucc) (y,l.castSucc) := by
    refine Fin.lastCases (motive:=fun j=>fkIntrinsicConnected u v a (x.1,i.castSucc) (y,j) →
      ∃ l : Fin S.card,fkIntrinsicConnected u v a (x.1,i.castSucc) (y,l.castSucc))
      ?_ (fun l hl=>⟨l,hl⟩) j H
    intro H
    let l : Fin S.card := ⟨0,hPos⟩
    have hLast : a (.inr (y,Fin.last S.card))=true := by
      have hn : ¬∃ k : Fin w.1,(w.2 k).1=Sum.inr y ∧ (w.2 k).2=1 := by
        rintro ⟨k,_,hk⟩
        exact (hW k).2.ne hk
      have hEnd : t' (Fin.last S.card)=1 := by
        simp [t',S]
      simp only [a,graphPoissonMarkedOpen,markedOpen,circleSampleMarkedBits,hEnd]
      simp [hn]
    have hSeam : fkIntrinsicConnected u v a (y,Fin.last S.card) (y,l.castSucc) := by
      apply Relation.EqvGen.rel
      refine ⟨.inr (y,Fin.last S.card),hLast,rfl,?_⟩
      change (y,Fin.last S.card+1)=(y,l.castSucc)
      rw [orderedWhole_finLast_next]
      rfl
    exact ⟨l,Relation.EqvGen.trans _ _ _ H hSeam⟩
  obtain ⟨l,hl⟩ := hLift
  refine ⟨y,hy,t l,hunit l,?_⟩
  let br := fun e : E×Fin (S.card+1)=>circleSampleMarkedBits w.2 t' (.inl e.1,e.2)
  let de := fun e : V×Fin (S.card+1)=>circleSampleMarkedBits w.2 t' (.inr e.1,e.2)
  have hMesh : Tendsto orderedFKDyadicMeshSize atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    have hp : n < (2:ℕ)^n := n.lt_two_pow_self
    unfold orderedFKDyadicMeshSize
    omega
  have he := hMesh.eventually (eventually_circleSampleGridBits_eq_marked w.2 t
    (S.orderEmbOfFin rfl).strictMono hunit hmark)
  filter_upwards [he] with n hn
  let M := orderedFKDyadicMeshSize n
  obtain ⟨m,hm,hmax,hcell,hgrid⟩ := hn
  have hO : graphPoissonSampleOpen w.2 M=markedOpen (meshMarkedBits m br) (meshMarkedBits m de) := by
    unfold graphPoissonSampleOpen
    rw [hgrid]
    rfl
  have hs : graphFKSrc (M:=M) s=markedSrc (P:=Fin (M+1)) s := by funext e; cases e <;> rfl
  have hd : graphFKDst (M:=M) d=markedDst d (fun j : Fin (M+1)=>j+1) := by funext e; cases e <;> rfl
  have hPhase (k : Fin S.card) :
      ((meshMarkedEquiv m hm hmax).symm (m k.castSucc)).1=k.castSucc := by
    have hh : (meshMarkedEquiv m hm hmax) ⟨k.castSucc,Fin.last _⟩=m k.castSucc :=
      meshMarkedEmbed_last m hm k.castSucc
    rw [←hh,Equiv.symm_apply_apply]
  have hmI : m i.castSucc=halfOpenCircleCell M x.2.val := by rw [hcell i,hi]
  change fkIntrinsicConnected (graphFKSrc s) (graphFKDst d)
    (orderedFKDyadicCodeMeshOpen (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) n)
      (x.1,halfOpenCircleCell M x.2.val) (y,halfOpenCircleCell M (t l))
  rw [orderedFKDyadicCodeMeshOpen_physical w hW,hO,hs,hd,←hmI,←hcell l,
    fkUniformMesh_markedConnected_iff m hm hmax,hPhase i,hPhase l]
  exact hl

end TFIMCKG
