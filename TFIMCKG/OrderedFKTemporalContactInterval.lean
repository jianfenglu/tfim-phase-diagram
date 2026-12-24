module
public import TFIMCKG.OrderedFKTemporalDefects

/-! A short-gap-free exposed column supplies an actual contact
interval in the same temporal component as the previously exposed
contact. The interval may go clockwise or counterclockwise. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Fin.NatCast

variable {V E : Type*}

private theorem orderedFKMeshShortPairs_mem_of_dist {M k : ℕ} (hk : k ≤ M)
    (u : Fin (M+1)) (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ k) :
    (u, u+(Nat.cast l : Fin (M+1))) ∈ orderedMeshShortPairs M k hk := by
  apply Finset.mem_image.mpr
  refine ⟨(u,⟨l-1,by omega⟩),Finset.mem_univ _,?_⟩
  have hcast : (⟨l-1+1,by omega⟩ : Fin (M+1)) = (Nat.cast l : Fin (M+1)) := by
    ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : l < M+1)]
    change l-1+1 = l
    omega
  simp only [hcast]

/-- Absence of a pair closer than twice the desired length leaves at
least one empty temporal arc from every contact clock. -/
theorem orderedMeshTemporalContact_oneDirection {M k : ℕ}
    (hk : 2*k ≤ M) (x : V) (w : GraphFKEdge V E M → Bool)
    (t : Fin (M+1)) (hGood : ¬orderedMeshTemporalDefect x (orderedMeshShortPairs M (2*k) hk) w) :
    (∀ j : ℕ, j < k → w (.inr (x,t+(Nat.cast j : Fin (M+1)))) = true) ∨
    (∀ j : ℕ, j < k → w (.inr (x,t-(Nat.cast (j+1:ℕ) : Fin (M+1)))) = true) := by
  by_cases h : ∀ j : ℕ, j < k → w (.inr (x,t+(Nat.cast j : Fin (M+1)))) = true
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨j,hjk,hj⟩ := h
    intro l hl
    cases he : w (.inr (x,t-(Nat.cast (l+1:ℕ) : Fin (M+1)))) with
    | true => rfl
    | false =>
      exfalso
      apply hGood
      let u := t-(Nat.cast (l+1:ℕ) : Fin (M+1))
      let a := l+1+j
      have ha₀ : 1 ≤ a := by dsimp [a]; omega
      have ha : a ≤ 2*k := by dsimp [a]; omega
      have hu : u+(Nat.cast a : Fin (M+1)) = t+(Nat.cast j : Fin (M+1)) := by
        change (t - (Nat.cast (l+1) : Fin (M+1))) + Nat.cast ((l+1)+j) = t + Nat.cast j
        rw [show (Nat.cast ((l+1)+j) : Fin (M+1)) = Nat.cast (l+1) + Nat.cast j from Nat.cast_add (l+1) j]
        abel
      refine ⟨(u,u+(Nat.cast a : Fin (M+1))),orderedFKMeshShortPairs_mem_of_dist hk u a ha₀ ha,he,?_⟩
      rw [hu]
      exact Bool.eq_false_iff.mpr hj

/-- Every regular exposed contact certifies k+1 time cells in its
literal FK cluster, and hence the physical bridge rate pays their
total mesh length. -/
theorem orderedMeshTemporalContact_interval {M k : ℕ}
    (hk : 2*k ≤ M) (s d : E → V) (mask : E → Bool)
    (x : V) (w : GraphFKEdge V E M → Bool) (t : Fin (M+1)) (y : GraphFKVertex V M)
    (hGood : ¬orderedMeshTemporalDefect x (orderedMeshShortPairs M (2*k) hk) w)
    (hContact : fkIntrinsicConnected (graphFKSrc s) (graphFKDst d)
      (maskedGraphMesh mask w) (x,t) y) :
    ∃ I : Finset (Fin (M+1)), I.card = k+1 ∧ ∀ u ∈ I,
      fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) (maskedGraphMesh mask w) (x,u) y := by
  classical
  let J := maskedGraphMesh mask w
  let C : GraphFKVertex V M → GraphFKVertex V M → Prop :=
    fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) J
  have hinj : Function.Injective (fun j : Fin (k+1) => (Nat.cast j.val : Fin (M+1))) := by
    intro j l h
    apply Fin.ext
    have hj : j.val < M+1 := by have := j.isLt; omega
    have hl : l.val < M+1 := by have := l.isLt; omega
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hl] using congrArg Fin.val h
  rcases orderedMeshTemporalContact_oneDirection hk x w t hGood with hF|hB
  · have hPath (j : ℕ) (hj : j ≤ k) : C (x,t) (x,t+(Nat.cast j : Fin (M+1))) := by
      induction j with
      | zero =>
        rw [Nat.cast_zero,add_zero]
        exact Relation.EqvGen.refl _
      | succ j ih =>
        apply Relation.EqvGen.trans _ (x,t+(Nat.cast j : Fin (M+1))) _ (ih (by omega))
        apply Relation.EqvGen.rel
        refine ⟨.inr (x,t+(Nat.cast j : Fin (M+1))),hF j (by omega),rfl,?_⟩
        change (x,t+(Nat.cast j : Fin (M+1))+1) = (x,t+(Nat.cast (j+1:ℕ) : Fin (M+1)))
        simp [Nat.cast_add,add_assoc]
    let f (j : Fin (k+1)) : Fin (M+1) := t+(Nat.cast j.val : Fin (M+1))
    have hf : Function.Injective f := by
      intro i j hij
      exact hinj (add_left_cancel hij)
    refine ⟨Finset.univ.map ⟨f,hf⟩,by simp,?_⟩
    intro u hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hu
    exact Relation.EqvGen.trans _ (x,t) _
      (Relation.EqvGen.symm _ _ (hPath j.val (by have := j.isLt; omega))) hContact
  · have hPath (j : ℕ) (hj : j ≤ k) : C (x,t) (x,t-(Nat.cast j : Fin (M+1))) := by
      induction j with
      | zero =>
        rw [Nat.cast_zero,sub_zero]
        exact Relation.EqvGen.refl _
      | succ j ih =>
        apply Relation.EqvGen.trans _ (x,t-(Nat.cast j : Fin (M+1))) _ (ih (by omega))
        apply Relation.EqvGen.symm
        apply Relation.EqvGen.rel
        refine ⟨.inr (x,t-(Nat.cast (j+1:ℕ) : Fin (M+1))),hB j (by omega),rfl,?_⟩
        change (x,t-(Nat.cast (j+1:ℕ) : Fin (M+1))+1) = (x,t-(Nat.cast j : Fin (M+1)))
        congr 1
        rw [Nat.cast_add,Nat.cast_one]
        abel
    let f (j : Fin (k+1)) : Fin (M+1) := t-(Nat.cast j.val : Fin (M+1))
    have hf : Function.Injective f := by
      intro i j hij
      exact hinj (sub_right_inj.mp hij)
    refine ⟨Finset.univ.map ⟨f,hf⟩,by simp,?_⟩
    intro u hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hu
    exact Relation.EqvGen.trans _ (x,t) _
      (Relation.EqvGen.symm _ _ (hPath j.val (by have := j.isLt; omega))) hContact

end TFIMCKG
