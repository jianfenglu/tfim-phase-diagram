module
public import TFIMCKG.CriticalGhostPin
public import TFIMCKG.FKCouplingMonotonicity
public import TFIMCKG.OrderedGraphTrotter

/-! Finite all-plus pinned spin means are exactly one connectivity
probability after identifying the pinned vertices. Pin-only loops are
kept with the same weights, so arbitrary graph/Trotter pin lists are
allowed. This realizes the needed coupling monotonicity without an
external Griffiths assumption. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators Topology

variable {V E : Type*} [Fintype V] [Fintype E]

abbrev orderedPinFreeVertex (P : Finset V) := {x : V // x ∉ P}

def orderedPinToGhost (P : Finset V) (x : V) : orderedPinFreeVertex P ⊕ Unit :=
  if h : x∈P then .inr () else .inl ⟨x,h⟩

private theorem orderedAllPlusPins_iff (lo hi : Finset V) (z : V→Bool) :
    fkPins lo hi true z↔∀ x∈lo∪hi,z x=true := by
  constructor
  · rintro ⟨hl,hh⟩ x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hl x hx
    · exact hh x hx
  · intro h
    exact ⟨fun x hx => h x (Finset.mem_union_left _ hx),
      fun x hx => h x (Finset.mem_union_right _ hx)⟩

def orderedAllPlusPinsGhostEquiv (lo hi : Finset V) :
    {z : V→Bool // fkPins lo hi true z} ≃
      {z : (orderedPinFreeVertex (lo∪hi) ⊕ Unit)→Bool // z (.inr ())=true} where
  toFun z := ⟨Sum.elim (fun x => z.1 x.val) (fun _ => true),rfl⟩
  invFun z := ⟨z.1∘orderedPinToGhost (lo∪hi),by
    apply (orderedAllPlusPins_iff lo hi _).mpr
    intro x hx
    simpa [Function.comp_def,orderedPinToGhost,hx] using z.2⟩
  left_inv z := by
    apply Subtype.ext
    funext x
    by_cases hx : x∈lo∪hi
    · simp [Function.comp_def,orderedPinToGhost,hx,(orderedAllPlusPins_iff lo hi _).mp z.2 x hx]
    · simp [Function.comp_def,orderedPinToGhost,hx]
  right_inv z := by
    apply Subtype.ext
    funext x
    rcases x with ⟨x,hx⟩|u
    · change z.1 (orderedPinToGhost (lo∪hi) x)=z.1 (.inl ⟨x,hx⟩)
      rw [orderedPinToGhost,dif_neg hx]
    · cases u
      exact z.2.symm

theorem orderedAllPlusPinsGhostEquiv_agree (lo hi : Finset V)
    (z : {z : V→Bool // fkPins lo hi true z}) (x : V) :
    (orderedAllPlusPinsGhostEquiv lo hi z).1 (orderedPinToGhost (lo∪hi) x)=z.1 x := by
  exact congrArg (fun q : {z : V→Bool // fkPins lo hi true z} => q.1 x)
    ((orderedAllPlusPinsGhostEquiv lo hi).left_inv z)

private theorem orderedAllPlus_sums_on_subtype {A : Type*} [Fintype A]
    (P : A→Prop) (F : A→ℝ) :
    (∑ a : A, if P a then F a else 0)=∑ a : {a // P a},F a.1 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter P) (fun a => by simp) F

theorem orderedAllPlusPinnedMean_eq_FK (s d : E→V) (lo hi : Finset V)
    (J : E→ℝ) (x : V) :
    let collapse := orderedPinToGhost (lo∪hi)
    fkPinnedExpectation s d lo hi J true (fun z=>spin (z x)) =
      fkFreeAverage (collapse∘s) (collapse∘d) J (fun b =>
        if fkIntrinsicConnected (collapse∘s) (collapse∘d) b (.inr ()) (collapse x) then 1 else 0) := by
  intro collapse
  let S := collapse∘s
  let D := collapse∘d
  let e := orderedAllPlusPinsGhostEquiv lo hi
  have hSpin (z : {z : V→Bool // fkPins lo hi true z}) (y : V) : (e z).1 (collapse y)=z.1 y :=
    orderedAllPlusPinsGhostEquiv_agree lo hi z y
  have hW (z : {z : V→Bool // fkPins lo hi true z}) :
      fkSpinWeight s d J z.1 = fkSpinWeight S D J (e z).1 := by
    unfold fkSpinWeight
    apply Finset.prod_congr rfl
    intro i _
    simp only [S,D,Function.comp_apply,hSpin]
  have hSum (f : Bool→ℝ) :
      (∑ z : {z : V→Bool // fkPins lo hi true z}, f (z.1 x)*fkSpinWeight s d J z.1) =
      ∑ z : {z : (orderedPinFreeVertex (lo∪hi) ⊕ Unit)→Bool // z (.inr ())=true},
        f (z.1 (collapse x))*fkSpinWeight S D J z.1 :=
    Fintype.sum_equiv e _ _ (fun z => by rw [hW z,hSpin z x])
  rw [fk_ghostConnection_eq_plusMean]
  unfold fkPinnedExpectation fkPinnedSpinPartition
  apply congrArg₂ (· / ·)
  · rw [orderedAllPlus_sums_on_subtype]
    refine Eq.trans ?_ ((hSum spin).trans ?_)
    · exact Finset.sum_congr (by ext a; simp) (fun a _ => rfl)
    symm
    convert (orderedAllPlus_sums_on_subtype
      (fun z : (orderedPinFreeVertex (lo∪hi) ⊕ Unit)→Bool => z (.inr ())=true)
      (fun z => spin (z (collapse x))*fkSpinWeight S D J z)) using 1
    all_goals
      apply Finset.sum_congr (by ext a; simp)
      intro a _
      first | rfl | cases h : a (.inr ()) <;> simp [h,S,D]
  · rw [orderedAllPlus_sums_on_subtype]
    have h := hSum (fun _ => 1)
    simp only [one_mul] at h
    refine Eq.trans ?_ (h.trans ?_)
    · exact Finset.sum_congr (by ext a; simp) (fun a _ => rfl)
    symm
    convert (orderedAllPlus_sums_on_subtype
      (fun z : (orderedPinFreeVertex (lo∪hi) ⊕ Unit)→Bool => z (.inr ())=true)
      (fkSpinWeight S D J)) using 1
    all_goals
      apply Finset.sum_congr (by ext a; simp)
      intro a _
      first | rfl | cases h : a (.inr ()) <;> simp [h,S,D]

theorem orderedAllPlusPinnedMean_mono (s d : E→V) (lo hi : Finset V)
    (J J' : E→ℝ) (hJ : ∀ e,0≤J e) (hle : ∀ e,J e≤J' e) (x : V) :
    fkPinnedExpectation s d lo hi J true (fun z => spin (z x)) ≤
      fkPinnedExpectation s d lo hi J' true (fun z => spin (z x)) := by
  rw [orderedAllPlusPinnedMean_eq_FK,orderedAllPlusPinnedMean_eq_FK]
  apply fkFreeAverage_coupling_mono _ _ J J' hJ hle
  · intro b
    split <;> norm_num
  · intro b b' h
    by_cases hb : fkIntrinsicConnected (orderedPinToGhost (lo∪hi)∘s)
        (orderedPinToGhost (lo∪hi)∘d) b (.inr ()) (orderedPinToGhost (lo∪hi) x)
    · simp [hb,fkIntrinsicConnected_mono h hb]
    · simp only [hb,ite_false]
      split <;> norm_num

theorem orderedAllPlusPinnedQuantumMean_mono (s d : E→V) (lo hi : Finset V)
    (hd : Disjoint lo hi) (J J' : E→ℝ) (hJ : ∀ e,0≤J e) (hle : ∀ e,J e≤J' e)
    (g : ℝ) (hg : 0<g) (x : V) :
    graphPinnedQuantumMean s d J g lo hi true (fun z => spin (z x)) ≤
      graphPinnedQuantumMean s d J' g lo hi true (fun z => spin (z x)) := by
  apply le_of_tendsto_of_tendsto'
    (graphFKExpectation_tendsto_quantumMean s d J g hg lo hi hd true
      (fun z => spin (z x)) (fun _ => 0))
    (graphFKExpectation_tendsto_quantumMean s d J' g hg lo hi hd true
      (fun z => spin (z x)) (fun _ => 0))
  intro M
  exact orderedAllPlusPinnedMean_mono (graphFKSrc s) (graphFKDst d)
    (graphPinColumns M lo) (graphPinColumns M hi) _ _
    (graphFKCoupling_nonneg M J g hg hJ) (by
      rintro (⟨e,t⟩|p)
      · exact div_le_div_of_nonneg_right (hle e) (by positivity)
      · exact le_rfl) (x,0)

end TFIMCKG
