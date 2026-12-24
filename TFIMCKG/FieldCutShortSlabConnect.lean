module
public import TFIMCKG.FieldCutShortSlabCoarse
/-! The good bonds of the short slab give genuine connections of the
physical time-zero spins, and good ghost marks connect those same rods. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {V E H : Type*}

theorem fieldSlabRod_connect {M m : ℕ} (s d : E → V) (h : H → V)
    (w : GhostTrotterEdge V E H M → Bool) (x : V)
    (hg : fieldSlabRodGood m x w) (t : Fin (M+1)) (ht : t.val ≤ m) :
    fkIntrinsicConnected (ghostTrotterSrc s h) (ghostTrotterDst d) w
      (.inl (x,0)) (.inl (x,t)) := by
  have C (n : ℕ) (hn : n ≤ t.val) :
      fkIntrinsicConnected (ghostTrotterSrc s h) (ghostTrotterDst d) w
        (.inl (x,0)) (.inl (x,⟨n,hn.trans_lt t.isLt⟩)) := by
    induction n with
    | zero => exact Relation.EqvGen.refl _
    | succ n ih =>
      have hn' : n ≤ t.val := by omega
      let k : Fin (M+1) := ⟨n,hn'.trans_lt t.isLt⟩
      have hk : k ∈ fieldSlabTimes M m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        change n < m; omega⟩
      let z : GhostTrotterEdge V E H M := .inl (.inr (x,k))
      have hz : w z = true := hg z (Finset.mem_map.mpr ⟨k,hk,rfl⟩)
      have hnext : k+1 = ⟨n+1,hn.trans_lt t.isLt⟩ := by
        apply Fin.ext
        have hs : n+1 < M+1 := hn.trans_lt t.isLt
        rw [Fin.val_add, Fin.val_one']
        change (n+1%(M+1))%(M+1)=n+1
        have hM : 1 < M+1 := by omega
        rw [Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt hs]
      refine Relation.EqvGen.trans _ (.inl (x,k)) _ ?_ ?_
      · change fkIntrinsicConnected (ghostTrotterSrc s h) (ghostTrotterDst d) w (.inl (x,0)) (.inl (x,k))
        exact ih hn'
      · exact Relation.EqvGen.rel _ _ ⟨z,hz,rfl,congrArg (fun b => Sum.inl (x,b)) hnext⟩
  exact C t.val le_rfl

def fieldSlabCoarseOpen {M : ℕ} (m : ℕ) (s d : E → V)
    (w : GhostTrotterEdge V E H M → Bool) (e : E) : Bool :=
  decide (fieldSlabCoarseGood m s d e w)

theorem fieldSlabCoarse_connect {M m : ℕ} (s d : E → V) (h : H → V)
    (w : GhostTrotterEdge V E H M → Bool) (x y : V)
    (hc : fkIntrinsicConnected s d (fieldSlabCoarseOpen m s d w) x y) :
    fkIntrinsicConnected (ghostTrotterSrc s h) (ghostTrotterDst d) w
      (.inl (x,0)) (.inl (y,0)) := by
  induction hc with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ hi => exact Relation.EqvGen.symm _ _ hi
  | trans _ _ _ _ _ h₁ h₂ => exact Relation.EqvGen.trans _ _ _ h₁ h₂
  | rel u v he =>
    obtain ⟨e,he,rfl,rfl⟩ := he
    have hg : fieldSlabCoarseGood m s d e w := of_decide_eq_true he
    obtain ⟨⟨hu,hv⟩,z,hz,ho⟩ := hg
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
    have hm : t.val ≤ m := (Finset.mem_filter.mp ht).2.le
    have H₁ := fieldSlabRod_connect s d h w (s e) hu t hm
    have H₂ := fieldSlabRod_connect s d h w (d e) hv t hm
    exact Relation.EqvGen.trans _ _ _ H₁
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨_,ho,rfl,rfl⟩)
        (Relation.EqvGen.symm _ _ H₂))

theorem fieldSlabGhost_connect {M m : ℕ} (s d : E → V) (h : H → V)
    (w : GhostTrotterEdge V E H M → Bool) (e : H)
    (hg : fieldSlabRodGood m (h e) w) (ho : fieldSlabGhostGood m e w) :
    fkIntrinsicConnected (ghostTrotterSrc s h) (ghostTrotterDst d) w
      (.inl (h e,0)) (.inr ()) := by
  obtain ⟨z,hz,hopen⟩ := ho
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hz
  exact Relation.EqvGen.trans _ _ _
    (fieldSlabRod_connect s d h w (h e) hg t (Finset.mem_filter.mp ht).2.le)
    (Relation.EqvGen.rel _ _ ⟨_,hopen,rfl,rfl⟩)

end TFIMCKG
