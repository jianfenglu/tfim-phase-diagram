module
public import TFIMCKG.OrderedFKWireQuotientExactCount
public import TFIMCKG.OrderedFKMeshMoments

/-! Marginalize any finite family of edges whose two endpoints are in
the wired shell. All physical interior and crossing labels are
retained and tested together. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E H : Type} [Fintype V] [Fintype E] [Fintype H]

omit [Fintype V] [Fintype E] [Fintype H] in
theorem orderedWireRetained_subgraph_connected (s d : E⊕H→V) (a : E→Bool) (x y : V) :
    fkIntrinsicConnected s d (Sum.elim a (fun _ : H=>false)) x y ↔
      fkIntrinsicConnected (s∘Sum.inl) (d∘Sum.inl) a x y := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨e,he,hx,hy⟩ := h
      cases e with
      | inl e => exact Relation.EqvGen.rel _ _ ⟨e,he,hx,hy⟩
      | inr e => exact False.elim (Bool.false_ne_true he)
    | refl x => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨e,he,hx,hy⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨.inl e,he,hx,hy⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

omit [Fintype V] [Fintype E] [Fintype H] in
private theorem orderedWireRetained_subgraph_clusters (s d : E⊕H→V) (a : E→Bool) :
    fkClusterSetoid s d (Sum.elim a (fun _ : H=>false)) =
      fkClusterSetoid (s∘Sum.inl) (d∘Sum.inl) a := by
  ext x y
  exact orderedWireRetained_subgraph_connected s d a x y

/-- Exact weighted sum identity for ANY jointly tested family of
interior or crossing tags, with no coupling restriction on dummy
pin-pin edges. -/
theorem orderedWireRetained_weighted_sum
    (s d : E⊕H→V) (J : E⊕H→ℝ) (P : Finset V) (hP : P.Nonempty)
    (hH : ∀ h : H,s (.inr h)∈P ∧ d (.inr h)∈P)
    (F : (E→Bool)→ℝ) :
    (∑ a : E⊕H→Bool,fkPinnedBondWeight s d P ∅ J true a * F (a∘Sum.inl)) =
      ∑ a : E→Bool,fkPinnedBondWeight (s∘Sum.inl) (d∘Sum.inl) P ∅ (J∘Sum.inl) true a*F a := by
  let e := Equiv.sumArrowEquivProdArrow E H Bool
  let LW (a : E→Bool) := fkPinnedBondWeight (s∘Sum.inl) (d∘Sum.inl) P ∅ (J∘Sum.inl) true a
  let RW (b : H→Bool) := fkBondWeight (J∘Sum.inr) b
  have hW (a : E→Bool) (b : H→Bool) :
      fkPinnedBondWeight s d P ∅ J true (Sum.elim a b)=LW a*RW b := by
    have hC : Nat.card (fkUnpinnedCluster s d (Sum.elim a b) (P:Set V)) =
        Nat.card (fkUnpinnedCluster s d (Sum.elim a (fun _ : H=>false)) (P:Set V)) :=
      orderedFKUnpinnedCluster_card_pinned_edges_irrelevant s d _ _ (P:Set V) (by exact hP)
        (fun x hx=>by cases x with
          | inl x=>rfl
          | inr h=>exact False.elim (hx (hH h)))
    have hC' : Nat.card (fkUnpinnedCluster s d (Sum.elim a (fun _ : H=>false)) (P:Set V)) =
        Nat.card (fkUnpinnedCluster (s∘Sum.inl) (d∘Sum.inl) a (P:Set V)) := by
      unfold fkUnpinnedCluster
      rw [orderedWireRetained_subgraph_clusters s d a]
    have hB : fkBondWeight J (Sum.elim a b)=fkBondWeight (J∘Sum.inl) a*RW b := by
      unfold fkBondWeight RW
      rw [Fintype.prod_sum_type]
      rfl
    unfold LW
    rw [fkPinnedBondWeight_plus_eq_unpinned_count,fkPinnedBondWeight_plus_eq_unpinned_count]
    simp only [Finset.coe_empty,Set.union_empty]
    rw [hC,hC',hB]
    ring
  let A (a : E⊕H→Bool) := fkPinnedBondWeight s d P ∅ J true a * F (a∘Sum.inl)
  have hR (z : (E→Bool)×(H→Bool)) : A (e.symm z) = LW z.1*F z.1*RW z.2 := by
    rcases z with ⟨a,b⟩
    change fkPinnedBondWeight s d P ∅ J true (Sum.elim a b)*F a=_
    rw [hW]
    ring
  change (∑ a,A a)=∑ a,LW a*F a
  rw [←Equiv.sum_comp e.symm A]
  simp_rw [hR]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ b,LW a*F a*RW b)=LW a*F a
  rw [←Finset.mul_sum]
  have hRW : ∑ b,RW b=1 := by
    let v := fun h : H=>1-Real.exp (-2*(J∘Sum.inr) h)
    have he (b : H→Bool) : RW b=bernoulliProductMass v b := by
      unfold RW fkBondWeight bernoulliProductMass
      apply Finset.prod_congr rfl
      intro h _
      cases b h <;> simp [v,bernoulliBitMass]
    simp_rw [he]
    exact bernoulliProduct_totalMass v
  rw [hRW,mul_one]

end TFIMCKG
