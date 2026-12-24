module
public import TFIMCKG.ExteriorFarPairedHistories
public import TFIMCKG.SpinCutPropagation
public import TFIMCKG.SpinBallGrowth

/-! Paired TFIM labels preserve physical incidence counts. The
weighted distance starts at the edge of the entire central support,
not at the single observer site. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exterior_far_paired_finset_disjoint (A B : Finset ι) :
    Disjoint (excitationPairedSet A) (excitationPairedSet B) ↔ Disjoint A B := by
  rw [Finset.disjoint_left,Finset.disjoint_left]
  constructor
  · intro h x hx hy
    exact h (a:=(x,false)) (Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩)
      (Finset.mem_product.mpr ⟨hy,Finset.mem_univ _⟩)
  · intro h x hx hy
    exact h (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1

theorem exterior_far_paired_support_subset {A B : Finset ι} (h : A⊆B) :
    excitationPairedSet A⊆excitationPairedSet B := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hx
  exact Finset.mem_product.mpr ⟨h h₁,h₂⟩

theorem exterior_far_label_overlap {L : ℕ} (b : Boundary)
    (U : Finset (CutTermLabel L b)) (i : CutTermLabel L b) :
    (Finset.univ.filter (fun j=>i∈spinTouch U (fun k=>excitationPairedSet (cutTermSupport k)) j)).card≤10 := by
  apply (Finset.card_le_card _).trans (card_cutTerm_overlap_le_ten i)
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  have hh := (Finset.mem_filter.mp h).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hd=>hh
    ((exterior_far_paired_finset_disjoint _ _).mpr hd)⟩

theorem exterior_far_label_initial_count {L : ℕ} (b : Boundary) (A : Finset (Site L)) :
    (Finset.univ.filter (fun i : CutTermLabel L b=>
      ¬Disjoint (excitationPairedSet A) (excitationPairedSet (cutTermSupport i)))).card≤A.card*5 := by
  let F (x : Site L) := Finset.univ.filter (fun j : CutTermLabel L b=>x∈cutTermSupport j)
  have hsub : (Finset.univ.filter (fun i : CutTermLabel L b=>
      ¬Disjoint (excitationPairedSet A) (excitationPairedSet (cutTermSupport i))))⊆A.biUnion F := by
    intro i hi
    have hd := (Finset.mem_filter.mp hi).2
    obtain ⟨x,hx,hi⟩ := Finset.not_disjoint_iff.mp
      (fun h=>hd ((exterior_far_paired_finset_disjoint _ _).mpr h))
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul A F 5 (fun x _=>card_cutTermLabel_incident b x))

theorem exterior_far_capped_distance_le {L : ℕ} (b : Boundary)
    (x y : Site L) (R : ℕ) :
    cutCappedDist L b x y R≤(tfimCutGraph L b).dist x y := by
  have h := SimpleGraph.edist_ne_top_iff_reachable.mpr (tfimCutGraph_reachable b x y)
  have hd : (tfimCutGraph L b).edist x y=((tfimCutGraph L b).dist x y:ℕ∞) :=
    (ENat.natCast_toNat h).symm
  unfold cutCappedDist
  rw [hd]
  by_cases hc : R≤(tfimCutGraph L b).dist x y
  · rw [min_eq_left (show (R:ℕ∞)≤_ by exact_mod_cast hc),ENat.toNat_natCast]
    exact hc
  · rw [min_eq_right (show _≤(R:ℕ∞) by exact_mod_cast (Nat.le_of_not_ge hc)),ENat.toNat_natCast]

def exteriorFarShiftedLabelDistance {L : ℕ} {b : Boundary} (x : Site L) (r R : ℕ)
    (j : CutTermLabel L b) : ℕ := cutTermDistance x R j-r

theorem exterior_far_label_zero_of_central {L : ℕ} (b : Boundary)
    (x : Site L) (r R : ℕ) (j : CutTermLabel L b)
    (hj : ¬Disjoint (excitationPairedSet (spinLightConeBall b x r))
      (excitationPairedSet (cutTermSupport j))) :
    exteriorFarShiftedLabelDistance x r R j=0 := by
  obtain ⟨y,hy,hj⟩ := Finset.not_disjoint_iff.mp
    (fun hd=>hj ((exterior_far_paired_finset_disjoint _ _).mpr hd))
  have hz : cutTermDistance x R j≤cutCappedDist L b x y R :=
    Finset.inf'_le (fun y=>cutCappedDist L b x y R) hj
  have hy' := (mem_spinLightConeBall_iff_dist b x y r).mp hy
  unfold exteriorFarShiftedLabelDistance
  have h := hz.trans (exterior_far_capped_distance_le b x y R)
  omega

theorem exterior_far_label_step {L : ℕ} (b : Boundary) (x : Site L) (r R : ℕ)
    (i j : CutTermLabel L b)
    (hj : ¬Disjoint (excitationPairedSet (cutTermSupport i))
      (excitationPairedSet (cutTermSupport j))) :
    exteriorFarShiftedLabelDistance x r R i≤exteriorFarShiftedLabelDistance x r R j+1 := by
  have h := cutTermDistance_step x R i j
    (fun hd=>hj ((exterior_far_paired_finset_disjoint _ _).mpr hd))
  unfold exteriorFarShiftedLabelDistance
  omega

theorem exterior_far_label_crossing {L : ℕ} (b : Boundary) (x : Site L) (r R : ℕ)
    (i : CutTermLabel L b) (hi : i∈cutCrossingLabels b (spinLightConeBall b x R)) :
    R-1-r≤exteriorFarShiftedLabelDistance x r R i := by
  cases i with
  | inl y => exact False.elim (Finset.notMem_empty _ (Finset.inl_mem_disjSum.mp hi))
  | inr e =>
    have hcross := Finset.mem_subtype.mp (Finset.inr_mem_disjSum.mp hi)
    have h := cutTermDistance_ge_crossing b x R e.2 hcross
    change R≤cutTermDistance x R (Sum.inr e : CutTermLabel L b)+1 at h
    unfold exteriorFarShiftedLabelDistance
    omega

end TFIMCKG
