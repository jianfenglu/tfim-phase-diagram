module

public import TFIMCKG.OrderedBoundaryQuotient
public import TFIMCKG.OrderedGhostTilt

/-! Use the exact exterior-wiring bounds inside the ghost-field derivative.
The exterior event can depend on any disjoint physical edge set, whereas
the tested connection still sees all physical and ghost edges. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

section Reindex
variable {V T U : Type*} [Fintype V] [Fintype T] [Fintype U]

def fkConditionalConnection (s d : T → V) (J : T → ℝ) (P : (T → Bool) → Prop) (x y : V) : ℝ :=
  (∑ a : T → Bool, if P a ∧ fkIntrinsicConnected s d a x y then fkFreeBondMarginal s d J a else 0) /
    (∑ a : T → Bool, if P a then fkFreeBondMarginal s d J a else 0)

def fkConditionalPartition (s d : T → V) (J : T → ℝ) (P : (T → Bool) → Prop) : ℝ :=
  ∑ a : T → Bool, if P a then fkFreeBondMarginal s d J a else 0

def fkReindexBits (e : U ≃ T) : (U → Bool) ≃ (T → Bool) where
  toFun a := a ∘ e.symm
  invFun b := b ∘ e
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

omit [Fintype V] [Fintype T] [Fintype U] in
theorem fkIntrinsicConnected_reindex (e : U ≃ T) (s d : T → V) (a : U → Bool) {x y : V} :
    fkIntrinsicConnected (s ∘ e) (d ∘ e) a x y ↔
      fkIntrinsicConnected s d (fkReindexBits e a) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    | rel x y h =>
      obtain ⟨i,hi,hs,hd⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨e i, by simpa [fkReindexBits] using hi,hs,hd⟩
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    | rel x y h =>
      obtain ⟨i,hi,hs,hd⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨e.symm i,hi,by simpa using hs,by simpa using hd⟩

private theorem fkFreeBondMarginal_reindex (e : U ≃ T) (s d : T → V) (J : T → ℝ) (a : U → Bool) :
    fkFreeBondMarginal (s ∘ e) (d ∘ e) (J ∘ e) a =
      fkFreeBondMarginal s d J (fkReindexBits e a) := by
  unfold fkFreeBondMarginal fkJointWeight
  have hC (z : V → Bool) : fkColorCompatible (s ∘ e) (d ∘ e) a z ↔
      fkColorCompatible s d (fkReindexBits e a) z := by
    constructor
    · intro h i hi
      simpa using h (e.symm i) hi
    · intro h i hi
      exact h (e i) (by simpa [fkReindexBits] using hi)
  have hw : fkBondWeight (J ∘ e) a = fkBondWeight J (fkReindexBits e a) := by
    unfold fkBondWeight
    apply Fintype.prod_equiv e
    intro i
    simp [fkReindexBits]
  simp only [hC,hw]

theorem fkConditionalPartition_reindex (e : U ≃ T) (s d : T → V) (J : T → ℝ)
    (P : (T→Bool) → Prop) :
    fkConditionalPartition (s ∘ e) (d ∘ e) (J ∘ e) (fun a => P (fkReindexBits e a)) =
      fkConditionalPartition s d J P := by
  unfold fkConditionalPartition
  apply Fintype.sum_equiv (fkReindexBits e)
  intro a
  rw [fkFreeBondMarginal_reindex]

theorem fkConditionalConnection_reindex (e : U ≃ T) (s d : T → V) (J : T → ℝ)
    (P : (T→Bool) → Prop) (x y : V) :
    fkConditionalConnection (s ∘ e) (d ∘ e) (J ∘ e) (fun a => P (fkReindexBits e a)) x y =
      fkConditionalConnection s d J P x y := by
  unfold fkConditionalConnection
  congr 1
  · apply Fintype.sum_equiv (fkReindexBits e)
    intro a
    rw [fkFreeBondMarginal_reindex,fkIntrinsicConnected_reindex]
  · exact fkConditionalPartition_reindex e s d J P

end Reindex

section Bound
variable {V T I O : Type*} [Fintype V] [Fintype T] [Fintype I] [Fintype O]

abbrev fkLocalConnectionMean (e : I ⊕ O ≃ T) (s d : T → V) (J : T → ℝ) (x y : V)
    (b : O → Bool) : ℝ :=
  finiteSliceMean (fkBoundarySliceWeight (s ∘ e) (d ∘ e) (J ∘ e))
    (fun a => if fkIntrinsicConnected (s ∘ e) (d ∘ e) (Sum.elim a.1 a.2) x y then 1 else 0) b

/-- Local conditional connection bounds after an arbitrary edge-label
decomposition. The same conditioning event can be exterior relative to
different local neighborhoods for different ghost terms. -/
theorem fkConditionalConnection_mem_local_Icc (e : I ⊕ O ≃ T) (s d : T → V) (J : T → ℝ)
    (hJ : ∀ i, 0 ≤ J i) (P : (T → Bool) → Prop) (P₀ : (O → Bool) → Prop)
    (hP : ∀ a : T → Bool, P a ↔ P₀ (a ∘ e ∘ Sum.inr))
    (hZ : 0 < fkConditionalPartition s d J P) (x y : V) :
    fkConditionalConnection s d J P x y ∈ Set.Icc
      (fkLocalConnectionMean e s d J x y (fun _ => false))
      (fkLocalConnectionMean e s d J x y (fkMaxExterior (J ∘ e))) := by
  classical
  have hp (a : I ⊕ O → Bool) : P (fkReindexBits e a) ↔ P₀ (a ∘ Sum.inr) := by
    rw [hP]
    have he : fkReindexBits e a ∘ e ∘ Sum.inr = a ∘ Sum.inr := by
      funext o
      simp [fkReindexBits]
    rw [he]
  let S := s ∘ e
  let D := d ∘ e
  let J' := J ∘ e
  have hz : 0 < ∑ b : O → Bool, if P₀ b then finiteSlicePartition (fkBoundarySliceWeight S D J') b else 0 := by
    have h := fkConditionalPartition_reindex e s d J P
    rw [← h] at hZ
    unfold fkConditionalPartition at hZ
    simp_rw [hp] at hZ
    let φ : ((O → Bool) × (I → Bool)) ≃ (I ⊕ O → Bool) := {
      toFun p := Sum.elim p.2 p.1
      invFun a := (a ∘ Sum.inr,a ∘ Sum.inl)
      left_inv _ := rfl
      right_inv a := by funext z; cases z <;> rfl }
    have hh :
        (∑ b : O → Bool, if P₀ b then finiteSlicePartition (fkBoundarySliceWeight S D J') b else 0) =
          ∑ a : I ⊕ O → Bool, if P₀ (a ∘ Sum.inr) then fkFreeBondMarginal S D J' a else 0 := by
      unfold finiteSlicePartition
      trans ∑ p : (O→Bool) × (I→Bool), if P₀ p.1 then fkFreeBondMarginal S D J' (φ p) else 0
      · rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : P₀ b
        · simp only [hb, ite_true, fkBoundarySliceWeight]
          rfl
        · simp [hb]
      · apply Fintype.sum_equiv φ
        rintro ⟨b,a⟩
        rfl
    rw [hh]
    convert hZ using 2
    ext z
    simp
  have h := fkBoundaryExteriorConnection_mem_Icc S D J' (fun i => hJ (e i)) x y P₀ hz
  dsimp only at h
  rw [fkBoundaryExteriorConnection_eq_bondSums] at h
  rw [← fkConditionalConnection_reindex e s d J P]
  unfold fkConditionalConnection
  simp_rw [hp]
  convert h using 2 <;> congr 1 <;>
    ext z <;> simp

end Bound
section Influence
variable {V E G I O : Type*} [Fintype V] [Fintype E] [Fintype G] [Fintype I] [Fintype O]

theorem fkConditionalPartition_pos_of_allClosed {T : Type*} [Fintype T]
    (s d : T → V) (J : T → ℝ) (hJ : ∀ i, 0 ≤ J i) (P : (T → Bool) → Prop)
    (hP : P (fun _ => false)) : 0 < fkConditionalPartition s d J P := by
  let W (a : T → Bool) := if P a then fkFreeBondMarginal s d J a else 0
  have hp : 0 < W (fun _ => false) := by
    unfold W
    rw [ite_eq_left hP, fkFreeBondMarginal, fkFreeBondWeight_eq_two_pow_clusters]
    exact mul_pos (by positivity) (Finset.prod_pos (fun _ _ => Real.exp_pos _))
  change 0 < ∑ a, W a
  apply hp.trans_le
  exact Finset.single_le_sum (f := W) (fun a _ => by
    unfold W
    split_ifs
    · exact fkFreeBondMarginal_nonneg s d J hJ a
    · rfl) (Finset.mem_univ (fun _ => false))

/-- On a ghost term whose local neighborhood is disjoint from the event,
its entire error term is bounded by the physical wired/free response
diameter. The event need not be monotone. -/
theorem fkGhostConnection_influence_le_boundary (s d : E → V) (u v : G → V)
    (J : E → ℝ) (D : G → ℝ) (t : ℝ) (P : (E → Bool) → Prop)
    (hJ : ∀ i, 0 ≤ fkAddGhostCoupling J D t i) (hp : P (fun _ => false))
    (e : I ⊕ O ≃ E ⊕ G) (P₀ : (O → Bool) → Prop)
    (hExt : ∀ a : E ⊕ G → Bool, P (a ∘ Sum.inl) ↔ P₀ (a ∘ e ∘ Sum.inr)) (x y : V) :
    let S := Sum.elim s u
    let T := Sum.elim d v
    let K := fkAddGhostCoupling J D t
    |fkGhostConditionalConnection s d u v J D P t x y -
      fkGhostConditionalConnection s d u v J D (fun _ => True) t x y| ≤
      fkLocalConnectionMean e S T K x y (fkMaxExterior (K ∘ e)) -
        fkLocalConnectionMean e S T K x y (fun _ => false) := by
  dsimp only
  let S := Sum.elim s u
  let T := Sum.elim d v
  let K := fkAddGhostCoupling J D t
  let P' := fun a : E ⊕ G → Bool => P (a ∘ Sum.inl)
  have hP' : P' (fun _ => false) := hp
  have hm := fkConditionalConnection_mem_local_Icc e S T K hJ P' P₀ hExt
    (fkConditionalPartition_pos_of_allClosed S T K hJ P' hP') x y
  have hn := fkConditionalConnection_mem_local_Icc e S T K hJ (fun _ => True) (fun _ => True)
    (fun _ => Iff.rfl) (fkConditionalPartition_pos_of_allClosed S T K hJ (fun _ => True) trivial) x y
  have heq (R : (E → Bool) → Prop) :
      fkGhostConditionalConnection s d u v J D R t x y =
      fkConditionalConnection S T K (fun a => R (a ∘ Sum.inl)) x y := by
    unfold fkGhostConditionalConnection fkConditionalConnection
    dsimp only [S,T,K]
    congr 1 <;> apply Finset.sum_congr (by ext; simp) <;> intro z _ <;> rfl
  rw [heq,heq]
  change |fkConditionalConnection S T K P' x y - fkConditionalConnection S T K (fun _ => True) x y| ≤ _
  exact abs_le.mpr ⟨by
    linarith [hm.1,hn.2], by linarith [hm.2,hn.1]⟩

end Influence

end TFIMCKG
