module
public import TFIMCKG.OrderedRectSpatial
public import TFIMCKG.CriticalSimonTorusEmbedding
public import TFIMCKG.OrderedFKCompareOrientation
public import TFIMCKG.OrderedGraphTrotter

/-! Exact equivalence between oriented rectangular bond indices in
the annulus/face arguments and the undirected physical free-square
bonds in the actual Trotter sampler. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedSquare_adjacent_iff_forward {n : ℕ} (x y : Site (n+1)) :
    adjacent .free x y=true↔orderedRectForward x y∨orderedRectForward y x := by
  simp only [adjacent,coordinateNeighbor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    orderedRectForward]
  constructor
  · rintro ⟨_,⟨h,h'⟩|⟨h,h'⟩⟩
    · exact h'.elim (fun he=>Or.inl (Or.inl ⟨h,he⟩))
        (fun he=>Or.inr (Or.inl ⟨h.symm,he⟩))
    · exact h'.elim (fun he=>Or.inl (Or.inr ⟨h,he⟩))
        (fun he=>Or.inr (Or.inr ⟨h.symm,he⟩))
  · intro h
    refine ⟨?_,?_⟩
    · intro he
      subst y
      rcases h with (⟨_,hz⟩|⟨_,hz⟩)|(⟨_,hz⟩|⟨_,hz⟩) <;> omega
    · rcases h with (⟨he,hz⟩|⟨he,hz⟩)|(⟨he,hz⟩|⟨he,hz⟩)
      · exact Or.inl ⟨he,Or.inl hz⟩
      · exact Or.inr ⟨he,Or.inl hz⟩
      · exact Or.inl ⟨he.symm,Or.inr hz⟩
      · exact Or.inr ⟨he.symm,Or.inr hz⟩

def orderedRectSquarePhysicalBond (n : ℕ) (e : OrderedRectBond n n) : SpinSpatialBond (n+1) .free :=
  ⟨{orderedRectBondSrc e,orderedRectBondDst e},Finset.mem_image.mpr
    ⟨(orderedRectBondSrc e,orderedRectBondDst e),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(orderedSquare_adjacent_iff_forward _ _).mpr
        (Or.inl (orderedRectBond_forward e))⟩,rfl⟩⟩

theorem orderedRectSquarePhysicalBond_inj (n : ℕ) :
    Function.Injective (orderedRectSquarePhysicalBond n) := by
  intro e f he
  have hSet : ({orderedRectBondSrc e,orderedRectBondDst e} : Finset (Site (n+1))) =
      {orderedRectBondSrc f,orderedRectBondDst f} := congrArg Subtype.val he
  have hs : orderedRectBondSrc e=orderedRectBondSrc f∨orderedRectBondSrc e=orderedRectBondDst f := by
    have hm : orderedRectBondSrc e ∈ ({orderedRectBondSrc e,orderedRectBondDst e} : Finset (Site (n+1))) := by simp
    rwa [hSet,Finset.mem_insert,Finset.mem_singleton] at hm
  have hd : orderedRectBondDst e=orderedRectBondSrc f∨orderedRectBondDst e=orderedRectBondDst f := by
    have hm : orderedRectBondDst e ∈ ({orderedRectBondSrc e,orderedRectBondDst e} : Finset (Site (n+1))) := by simp
    rwa [hSet,Finset.mem_insert,Finset.mem_singleton] at hm
  have hne : orderedRectBondSrc e≠orderedRectBondDst e := by
    intro h
    have hf := orderedRectBond_forward e
    rw [h] at hf
    exact orderedRectForward_not_rev hf hf
  rcases hs with hs|hs <;> rcases hd with hd|hd
  · exact (hne (hs.trans hd.symm)).elim
  · exact orderedRectBond_eq hs hd
  · exact (orderedRectForward_not_rev (orderedRectBond_forward f) (by
      rw [←hs,←hd]
      exact orderedRectBond_forward e)).elim
  · exact (hne (hs.trans hd.symm)).elim

theorem orderedRectSquarePhysicalBond_surj (n : ℕ) :
    Function.Surjective (orderedRectSquarePhysicalBond n) := by
  intro e
  have hF := (orderedSquare_adjacent_iff_forward _ _).mp (simonSpatial_adjacent_of_bond e)
  rcases hF with h|h
  · obtain ⟨f,hs,hd⟩ := orderedRectForward_has_bond h
    refine ⟨f,Subtype.ext ?_⟩
    change ({orderedRectBondSrc f,orderedRectBondDst f} : Finset (Site (n+1)))=e.val
    rw [hs,hd,fkSpatialEdgePair_unordered e]
    rfl
  · obtain ⟨f,hs,hd⟩ := orderedRectForward_has_bond h
    refine ⟨f,Subtype.ext ?_⟩
    change ({orderedRectBondSrc f,orderedRectBondDst f} : Finset (Site (n+1)))=e.val
    rw [hs,hd,fkSpatialEdgePair_unordered e,Finset.pair_comm]
    rfl

def orderedRectSquareMeshEquiv (n M : ℕ) :
    GraphFKEdge (OrderedRectSite n n) (OrderedRectBond n n) M ≃ FKTrotterEdge (n+1) M .free :=
  Equiv.sumCongr (Equiv.prodCongr
    (Equiv.ofBijective _ ⟨orderedRectSquarePhysicalBond_inj n,orderedRectSquarePhysicalBond_surj n⟩)
    (Equiv.refl _)) (Equiv.refl _)

theorem orderedRectSquareMesh_strength (n M : ℕ) (K g : ℝ)
    (a : GraphFKEdge (OrderedRectSite n n) (OrderedRectBond n n) M) :
    graphFKCoupling M (fun _=>K) g a=fkTrotterCoupling K g (orderedRectSquareMeshEquiv n M a) := by
  rcases a with a|a <;> rfl

theorem orderedRectSquarePhysicalBond_incidence (n : ℕ) (e : OrderedRectBond n n) :
    let f := orderedRectSquarePhysicalBond n e
    (orderedRectBondSrc e=spinSpatialSrc f ∧ orderedRectBondDst e=spinSpatialDst f)∨
      (orderedRectBondSrc e=spinSpatialDst f ∧ orderedRectBondDst e=spinSpatialSrc f) := by
  intro f
  have hSet : ({orderedRectBondSrc e,orderedRectBondDst e} : Finset (Site (n+1))) =
      {spinSpatialSrc f,spinSpatialDst f} := fkSpatialEdgePair_unordered f
  have hs : orderedRectBondSrc e=spinSpatialSrc f∨orderedRectBondSrc e=spinSpatialDst f := by
    have hm : orderedRectBondSrc e ∈ ({orderedRectBondSrc e,orderedRectBondDst e} : Finset (Site (n+1))) := by simp
    rwa [hSet,Finset.mem_insert,Finset.mem_singleton] at hm
  have hd : orderedRectBondDst e=spinSpatialSrc f∨orderedRectBondDst e=spinSpatialDst f := by
    have hm : orderedRectBondDst e ∈ ({orderedRectBondSrc e,orderedRectBondDst e} : Finset (Site (n+1))) := by simp
    rwa [hSet,Finset.mem_insert,Finset.mem_singleton] at hm
  have hn : orderedRectBondSrc e≠orderedRectBondDst e := by
    intro h
    have hf := orderedRectBond_forward e
    rw [h] at hf
    exact orderedRectForward_not_rev hf hf
  rcases hs with hs|hs <;> rcases hd with hd|hd
  · exact (hn (hs.trans hd.symm)).elim
  · exact Or.inl ⟨hs,hd⟩
  · exact Or.inr ⟨hs,hd⟩
  · exact (hn (hs.trans hd.symm)).elim

theorem orderedRectSquareMesh_incidence (n M : ℕ) :
    OrderedFKSameUndirected
      (graphFKSrc (M:=M) (@orderedRectBondSrc n n)) (graphFKDst (M:=M) (@orderedRectBondDst n n))
      (fkTrotterSrc ∘ orderedRectSquareMeshEquiv n M) (fkTrotterDst ∘ orderedRectSquareMeshEquiv n M) := by
  intro a
  rcases a with ⟨e,t⟩|⟨x,t⟩
  · rcases orderedRectSquarePhysicalBond_incidence n e with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact Or.inl ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
    · exact Or.inr ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

end TFIMCKG
