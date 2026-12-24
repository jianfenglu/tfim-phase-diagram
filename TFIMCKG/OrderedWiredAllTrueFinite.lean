module
public import TFIMCKG.OrderedWiredMarkedTraceStability

/-! The wired plus conditional all-true event only charges clusters
that hit the observed list and avoid the pinned spatial column.
No factor of a half is paid by a cluster already known to hit a pin. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology

variable {V E I : Type} [Fintype V] [Fintype I]

abbrev OrderedFKUnpinnedHitCluster (s d : E→V) (a : E→Bool) (P : Set V) (x : I→V) :=
  {q : fkUnpinnedCluster s d a P // ∃ i, Quotient.mk (fkClusterSetoid s d a) (x i)=q.val}

theorem orderedFKPinnedTrace_freeCount (s d : E→V) (a : E→Bool) (P : Set V) (x : I→V) :
    (orderedFKColorTrace_freeLabels (orderedFKPinnedTrace s d a P x)).card =
      Nat.card (OrderedFKUnpinnedHitCluster s d a P x) := by
  let D : Finset I := Finset.univ.filter (fun i=>¬orderedFKHitsPin s d a P (x i))
  let row (i j : I) : Bool :=
    !decide (orderedFKHitsPin s d a P (x j)) &&
      decide (fkIntrinsicConnected s d a (x i) (x j))
  let C := OrderedFKUnpinnedHitCluster s d a P x
  let _ : Finite (fkUnpinnedCluster s d a P) := by unfold fkUnpinnedCluster; infer_instance
  let _ : Finite C := by dsimp [C,OrderedFKUnpinnedHitCluster]; infer_instance
  let _ : Fintype C := Fintype.ofFinite C
  let cls (i : I) (hi : i∈D) : C :=
    ⟨⟨Quotient.mk _ (x i),fun y hy he=>(Finset.mem_filter.mp hi).2
      ⟨y,hy,Relation.EqvGen.symm _ _ (Quotient.exact he)⟩⟩,i,rfl⟩
  have hk (i : I) (hi : i∈D) (j : I) (hj : j∈D) : row i=row j ↔ cls i hi=cls j hj := by
    constructor
    · intro h
      have he : fkIntrinsicConnected s d a (x i) (x i) := Relation.EqvGen.refl _
      have hjc : fkIntrinsicConnected s d a (x j) (x i) := by
        have H := congrFun h i
        simpa [row,(Finset.mem_filter.mp hi).2,he,eq_comm] using H
      apply Subtype.ext
      apply Subtype.ext
      exact (Quotient.sound hjc).symm
    · intro h
      have h' : Quotient.mk (fkClusterSetoid s d a) (x i)=Quotient.mk _ (x j) :=
        congrArg (fun c : C=>c.val.val) h
      have hij : fkIntrinsicConnected s d a (x i) (x j) := Quotient.exact h'
      funext k
      by_cases hk : orderedFKHitsPin s d a P (x k)
      · simp [row,hk]
      · have hcon : fkIntrinsicConnected s d a (x i) (x k) ↔
            fkIntrinsicConnected s d a (x j) (x k) :=
          ⟨fun h=>Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ hij) h,fun h=>Relation.EqvGen.trans _ _ _ hij h⟩
        simp only [row,hcon]
  have hD : (Finset.univ.filter (fun i : I=>decide (orderedFKHitsPin s d a P (x i))=false))=D := by
    ext i
    simp [D]
  unfold orderedFKColorTrace_freeLabels orderedFKPinnedTrace
  dsimp only
  rw [hD]
  change (D.image row).card=Nat.card C
  rw [Nat.card_eq_fintype_card,←Finset.card_univ]
  have hex (r : I→Bool) (hr : r∈D.image row) : ∃ i∈D, row i=r := Finset.mem_image.mp hr
  let rep (r : I→Bool) (hr : r∈D.image row) := Classical.choose (hex r hr)
  have hrep (r : I→Bool) (hr : r∈D.image row) : rep r hr∈D ∧ row (rep r hr)=r :=
    Classical.choose_spec (hex r hr)
  refine Finset.card_bij (fun r hr=>cls _ (hrep r hr).1) (fun _ _=>Finset.mem_univ _) ?_ ?_
  · intro r hr t ht he
    exact (hrep r hr).2.symm.trans (((hk _ (hrep r hr).1 _ (hrep t ht).1).mpr he).trans (hrep t ht).2)
  · intro c _
    obtain ⟨i,hi⟩ := c.property
    have hn : ¬orderedFKHitsPin s d a P (x i) := by
      rintro ⟨y,hy,h⟩
      exact c.val.property y hy ((Quotient.sound h).symm.trans hi)
    let hiD : i∈D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    let hr : row i∈D.image row := Finset.mem_image.mpr ⟨i,hiD,rfl⟩
    refine ⟨row i,hr,((hk _ (hrep _ hr).1 _ hiD).mp ((hrep _ hr).2)).trans ?_⟩
    exact Subtype.ext (Subtype.ext hi)

theorem orderedFKUnpinnedHit_add_unpinned
    (s d : E→V) (a : E→Bool) (P : Set V) (x : I→V) :
    Nat.card (OrderedFKUnpinnedHitCluster s d a P x) +
      Nat.card (fkUnpinnedCluster s d a (P∪Set.range x)) =
      Nat.card (fkUnpinnedCluster s d a P) := by
  let B := fkUnpinnedCluster s d a P
  let T (q : B) := ∃ i,Quotient.mk (fkClusterSetoid s d a) (x i)=q.val
  let E : fkUnpinnedCluster s d a (P∪Set.range x) ≃ {q : B // ¬T q} :=
    { toFun := fun q=>⟨⟨q.val,fun y hy=>q.property y (.inl hy)⟩,
        fun ⟨i,hi⟩=>q.property (x i) (.inr ⟨i,rfl⟩) hi⟩
      invFun := fun q=>⟨q.val.val,fun y hy=>by
        rcases hy with h|⟨i,rfl⟩
        · exact q.val.property y h
        · exact fun he=>q.property ⟨i,he⟩⟩
      left_inv := fun q=>Subtype.ext rfl
      right_inv := fun q=>Subtype.ext (Subtype.ext rfl) }
  let _ : Finite B := by dsimp [B,fkUnpinnedCluster]; infer_instance
  let _ : Finite (OrderedFKUnpinnedHitCluster s d a P x) := by
    change Finite {q : B // T q}
    infer_instance
  rw [Nat.card_congr E,←Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl T)

theorem orderedFKPinned_plusTrace_countIdentity
    (s d : E→V) (a : E→Bool) (P : Set V) (x : I→V) :
    (2:ℝ)^Nat.card (fkUnpinnedCluster s d a P) *
      orderedFKColorTrace_allTrue (Measure.dirac true) (orderedFKPinnedTrace s d a P x) =
      (2:ℝ)^Nat.card (fkUnpinnedCluster s d a (P∪Set.range x)) := by
  have hOne : (Measure.dirac true).real ({true}:Set Bool)=1 := by simp [measureReal_def]
  have hc := orderedFKPinnedTrace_freeCount s d a P x
  unfold orderedFKColorTrace_allTrue
  simp only [hOne,ite_self,mul_one]
  rw [hc,←orderedFKUnpinnedHit_add_unpinned s d a P x,pow_add,inv_pow]
  field_simp

variable [Fintype E]

/-- Fixed-mesh plus-pinned spin expectation equals the physical FK
tilted expectation with an explicit boundary-aware color kernel. -/
theorem orderedFKPinned_plusSpinWord_eq_trace
    (s d : E→V) (J : E→ℝ) (P : Finset V) (x : I→V) :
    (∑ σ : V→Bool,(if ∀ z∈P,σ z=true then
      (if ∀ i,σ (x i)=true then 1 else 0)*fkSpinWeight s d J σ else 0)) /
      (∑ σ : V→Bool,if ∀ z∈P,σ z=true then fkSpinWeight s d J σ else 0) =
    ((∑ a, fkBondWeight J a * ((2:ℝ)^Nat.card (fkUnpinnedCluster s d a (P:Set V)) *
        orderedFKColorTrace_allTrue (Measure.dirac true) (orderedFKPinnedTrace s d a (P:Set V) x))) /
      (∑ a, fkBondWeight J a * (2:ℝ)^Nat.card (fkUnpinnedCluster s d a (P:Set V)))) := by
  let T : Finset V := Finset.univ.image x
  have hr : (T:Set V)=Set.range x := by ext z; simp [T]
  let p (σ : V→Bool) := ∀ z∈P,σ z=true
  let pt (σ : V→Bool) := ∀ z∈P∪T,σ z=true
  have hp (σ : V→Bool) : pt σ ↔ p σ ∧ ∀ i,σ (x i)=true := by
    unfold pt p
    simp [T,Finset.mem_union,forall_and,or_imp]
  have hSpin (P' : Finset V) :
      (∑ σ : V→Bool,if ∀ z∈P',σ z=true then fkSpinWeight s d J σ else 0) =
      (∏ e,Real.exp (J e)) * ∑ a, fkPinnedBondWeight s d P' ∅ J true a := by
    have h (σ : V→Bool) :
        (if ∀ z∈P',σ z=true then fkSpinWeight s d J σ else 0) =
        (∏ e,Real.exp (J e)) *
          (∑ a,if fkPins P' ∅ true σ then fkJointWeight s d J a σ else 0) := by
      rw [fkSpinWeight_eq_sum_fkJointWeight]
      by_cases ht : ∀ z∈P',σ z=true <;> simp [ht,fkPins]
    simp_rw [h,← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    rfl
  have hNum :
      (∑ σ : V→Bool,if p σ then (if ∀ i,σ (x i)=true then 1 else 0)*fkSpinWeight s d J σ else 0) =
      ∑ σ : V→Bool,if pt σ then fkSpinWeight s d J σ else 0 := by
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hP : p σ <;> by_cases hT : ∀ i,σ (x i)=true <;> simp [hp,hP,hT]
  change ((∑ σ,if p σ then (if ∀ i,σ (x i)=true then 1 else 0)*fkSpinWeight s d J σ else 0)/
    (∑ σ,if p σ then fkSpinWeight s d J σ else 0))=_
  rw [hNum,show (∑ σ,if pt σ then fkSpinWeight s d J σ else 0)=_ from hSpin (P∪T),
    show (∑ σ,if p σ then fkSpinWeight s d J σ else 0)=_ from hSpin P,
    mul_div_mul_left _ _ (Finset.prod_pos (fun e _=>Real.exp_pos (J e))).ne']
  simp_rw [fkPinnedBondWeight_plus_eq_unpinned_count,Finset.coe_empty,Set.union_empty,
    Finset.coe_union,hr,orderedFKPinned_plusTrace_countIdentity]
  apply congrArg₂ (·/·) <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring

end TFIMCKG
