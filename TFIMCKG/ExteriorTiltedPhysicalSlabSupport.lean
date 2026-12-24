module
public import TFIMCKG.ExteriorTiltedPlanarLabelCollar
public import TFIMCKG.ExteriorCommonCollarCut
import all TFIMCKG.ExteriorCommonCollarCut

/-! Literal split of the physical short-slab Hamiltonian. The same removed
matrix E works in the source collar and in the defect's central collar,
and remains exterior to the latter throughout reinstatement. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ} {b : Boundary}

def exteriorTiltLabelNear (b : Boundary) (j k : CutTermLabel L b) (w : ℕ) : Prop :=
  ∃u∈cutTermSupport j, ∃v∈cutTermSupport k, (tfimCutGraph L b).dist u v≤w

def exteriorTiltRemovedLabels (b : Boundary) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) : Finset (CutTermLabel L b) :=
  Finset.univ.filter fun k=>k∉exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ) ∧
    exteriorTiltLabelNear b j k w

def exteriorTiltKeptFrozenLabels (b : Boundary) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) : Finset (CutTermLabel L b) :=
  Finset.univ.filter fun k=>k∉exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ) ∧
    ¬exteriorTiltLabelNear b j k w

def exteriorTiltPhysicalTerm (K g : ℝ→ℝ) (j : CutTermLabel L b) (s : ℝ) :
    SpinCutMatrix (Site L) := cutTermMatrix (K s) (g s) j

def exteriorTiltRemovedMatrix (K g : ℝ→ℝ) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (s u : ℝ) : SpinCutMatrix (Site L) :=
  ∑ k∈exteriorTiltRemovedLabels b i ρ w j,
    (exteriorTiltPhysicalTerm K g k s-exteriorTiltPhysicalTerm K g k u)

def exteriorTiltKeptField (K g : ℝ→ℝ) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (F : SpinCutMatrix (Site L)) (s u : ℝ) :
    SpinCutMatrix (Site L) :=
  F+∑ k∈exteriorTiltKeptFrozenLabels b i ρ w j,
    (exteriorTiltPhysicalTerm K g k s-exteriorTiltPhysicalTerm K g k u)

private theorem exterior_tilt_mem_label_iff {U : Finset (Site L)} {j : CutTermLabel L b} :
    j∈exteriorTiltLabelsMeeting b U ↔ ∃ x∈U,x∈cutTermSupport j := by
  simp [exteriorTiltLabelsMeeting]

private theorem exterior_tilt_cutTerm_support_in {U : Set (Site L)} (K g : ℝ→ℝ)
    (j : CutTermLabel L b) (s u : ℝ) (h : (cutTermSupport j:Set (Site L))⊆U) :
    exteriorTiltPhysicalTerm K g j s-exteriorTiltPhysicalTerm K g j u∈spinCutAlgebra U :=
  (spinCutAlgebra U).sub_mem
    (exterior_spinCut_mono h (cutTerm_mem_support (K s) (g s) j))
    (exterior_spinCut_mono h (cutTerm_mem_support (K u) (g u) j))

private theorem exterior_tilt_inactive_support {i : Site L} {ρ : ℕ} {k : CutTermLabel L b}
    (hk : k∉exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)) :
    (cutTermSupport k:Set (Site L))⊆((spinLightConeBall b i ρ:Set (Site L))ᶜ) := by
  intro x hx h0
  exact hk (exterior_tilt_mem_label_iff.mpr ⟨x,h0,hx⟩)

theorem exterior_tilt_removed_matrix_support (K g : ℝ→ℝ) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (s u : ℝ) :
    exteriorTiltRemovedMatrix K g i ρ w j s u∈
      spinCutAlgebra ((spinLightConeBall b i ρ:Set (Site L))ᶜ) := by
  unfold exteriorTiltRemovedMatrix
  apply (spinCutAlgebra _).sum_mem
  intro k hk
  exact exterior_tilt_cutTerm_support_in K g k s u
    (exterior_tilt_inactive_support (Finset.mem_filter.mp hk).2.1)

theorem exterior_tilt_kept_field_source_support (K g : ℝ→ℝ) (i x : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (hx : x∈cutTermSupport j)
    (F : SpinCutMatrix (Site L)) (s u : ℝ)
    (hF : F∈spinCutAlgebra ((spinLightConeBall b x (w+1):Set (Site L))ᶜ)) :
    exteriorTiltKeptField K g i ρ w j F s u∈
      spinCutAlgebra ((spinLightConeBall b x (w+1):Set (Site L))ᶜ) := by
  unfold exteriorTiltKeptField
  apply (spinCutAlgebra _).add_mem hF
  apply (spinCutAlgebra _).sum_mem
  intro k hk
  apply exterior_tilt_cutTerm_support_in K g k s u
  intro y hy hY
  have hy' := (mem_spinLightConeBall_iff_dist b x y (w+1)).mp hY
  exact (Finset.mem_filter.mp hk).2.2 ⟨x,hx,y,hy,by omega⟩

theorem exterior_tilt_kept_field_central_support (K g : ℝ→ℝ) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (F : SpinCutMatrix (Site L)) (s u : ℝ)
    (hF : F∈spinCutAlgebra ((spinLightConeBall b i ρ:Set (Site L))ᶜ)) :
    exteriorTiltKeptField K g i ρ w j F s u∈
      spinCutAlgebra ((spinLightConeBall b i ρ:Set (Site L))ᶜ) := by
  unfold exteriorTiltKeptField
  apply (spinCutAlgebra _).add_mem hF
  apply (spinCutAlgebra _).sum_mem
  intro k hk
  exact exterior_tilt_cutTerm_support_in K g k s u
    (exterior_tilt_inactive_support (Finset.mem_filter.mp hk).2.1)

/-- The actual path is unchanged on active labels. Removing the nearby
frozen terms leaves an exact common background for the low clocks. -/
theorem exterior_tilted_slab_literal_split (K g : ℝ→ℝ) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (F : SpinCutMatrix (Site L)) (s u : ℝ) :
    let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)
    exteriorTiltTrimHamiltonian J (exteriorTiltPhysicalTerm K g) F s u =
      hamiltonian L b (K u) (g u)+exteriorTiltKeptField K g i ρ w j F s u+
        exteriorTiltRemovedMatrix K g i ρ w j s u := by
  intro J
  let T := exteriorTiltPhysicalTerm (b:=b) (L:=L) K g
  let k₁ := exteriorTiltKeptFrozenLabels b i ρ w j
  let k₂ := exteriorTiltRemovedLabels b i ρ w j
  have hbase : ∑ k,T k u=hamiltonian L b (K u) (g u) :=
    exterior_all_term_labels L b (K u) (g u)
  have hsplit :
      (∑ k,if k∈J then T k u else T k s) =
      (∑ k,T k u)+(∑ k∈k₁,(T k s-T k u))+(∑ k∈k₂,(T k s-T k u)) := by
    unfold k₁ k₂
    rw [exteriorTiltKeptFrozenLabels,exteriorTiltRemovedLabels,
      Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change (if k∈J then T k u else T k s) =
      (T k u+(if k∉J ∧ ¬exteriorTiltLabelNear b j k w then T k s-T k u else 0))+
        (if k∉J ∧ exteriorTiltLabelNear b j k w then T k s-T k u else 0)
    by_cases ha : k∈J <;> by_cases hn : exteriorTiltLabelNear b j k w <;> simp [ha,hn] <;> abel
  unfold exteriorTiltTrimHamiltonian exteriorTiltKeptField exteriorTiltRemovedMatrix
  rw [hsplit,hbase]
  change F+(hamiltonian L b (K u) (g u)+(∑ k∈k₁,(T k s-T k u))+
    (∑ k∈k₂,(T k s-T k u))) =
    hamiltonian L b (K u) (g u)+(F+(∑ k∈k₁,(T k s-T k u)))+
      (∑ k∈k₂,(T k s-T k u))
  abel

theorem exterior_tilted_removed_card (b : Boundary) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) :
    (exteriorTiltRemovedLabels b i ρ w j).card≤10*(2*(w+1)+1)^2 := by
  apply (Finset.card_le_card ?_).trans (exterior_tilt_frozen_near_count b j w)
  intro k hk
  obtain ⟨hU,_,hnear⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hU,hnear⟩

theorem exterior_tilted_removed_norm (K g : ℝ→ℝ) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (s u h : ℝ) (hh : 0≤h)
    (hVar : ∀k : CutTermLabel L b,‖exteriorTiltPhysicalTerm K g k s-
      exteriorTiltPhysicalTerm K g k u‖≤h) :
    ‖exteriorTiltRemovedMatrix K g i ρ w j s u‖≤(10*(2*(w+1)+1)^2:ℕ)*h := by
  unfold exteriorTiltRemovedMatrix
  have hc := exterior_tilted_removed_card b i ρ w j
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _k∈exteriorTiltRemovedLabels b i ρ w j,h := Finset.sum_le_sum fun k _=>hVar k
    _ = ((exteriorTiltRemovedLabels b i ρ w j).card:ℝ)*h := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh

theorem exterior_tilted_no_charge_no_removed (K g : ℝ→ℝ) (i : Site L) (ρ w : ℕ)
    (j : CutTermLabel L b) (s u : ℝ)
    (hJ : j∈exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ))
    (hNo : j∉exteriorTiltBoundaryLabels b i ρ w) :
    exteriorTiltRemovedMatrix K g i ρ w j s u=0 := by
  have he : exteriorTiltRemovedLabels b i ρ w j=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact hNo (Finset.mem_filter.mpr ⟨hJ,k,(Finset.mem_filter.mp hk).2.1,
      (Finset.mem_filter.mp hk).2.2⟩)
  simp [exteriorTiltRemovedMatrix,he]

theorem exterior_tilt_active_source_collar_inside_slab (i x : Site L) (ρ w W : ℕ)
    (j : CutTermLabel L b) (hx : x∈cutTermSupport j) (hW : w+1≤W)
    (hJ : j∈exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)) :
    spinLightConeBall b x (w+1)⊆spinLightConeBall b i (ρ+W) := by
  obtain ⟨z,hzi,hzj⟩ := exterior_tilt_mem_label_iff.mp hJ
  have hdz := (mem_spinLightConeBall_iff_dist b i z ρ).mp hzi
  have hdx := (tfimCutGraph_reachable b i z).dist_triangle_left x
  have hjx := exterior_tilt_cutTerm_diameter b j z x hzj hx
  intro y hy
  have hdy := (mem_spinLightConeBall_iff_dist b x y (w+1)).mp hy
  have hdi := (tfimCutGraph_reachable b i x).dist_triangle_left y
  apply (mem_spinLightConeBall_iff_dist b i y (ρ+W)).mpr
  omega

theorem exterior_tilt_far_source_clock_disjoint (i x : Site L) (R rj : ℕ)
    (h : R+rj≤(tfimCutGraph L b).dist i x) :
    Disjoint (spinLightConeBall b i R) (spinLightConeBall b x rj) := by
  rw [Finset.disjoint_left]
  intro y hi hx
  have h₁ := (mem_spinLightConeBall_iff_dist b i y R).mp hi
  have h₂ := (mem_spinLightConeBall_iff_dist b x y rj).mp hx
  have h₃ := (tfimCutGraph_reachable b i y).dist_triangle_left x
  rw [SimpleGraph.dist_comm (u:=y) (v:=x)] at h₃
  omega

/-- The discarded part is simultaneously exterior to the central
collar and to the buffered source ball. -/
theorem exterior_tilt_slab_field_both_supports (K g : ℝ→ℝ) (i x : Site L) (ρ w W : ℕ)
    (j : CutTermLabel L b) (hx : x∈cutTermSupport j) (hW : w+1≤W)
    (hJ : j∈exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ))
    (F : SpinCutMatrix (Site L)) (s u : ℝ)
    (hF : F∈spinCutAlgebra ((spinLightConeBall b i (ρ+W):Set (Site L))ᶜ)) :
    let F₀ := exteriorTiltKeptField K g i ρ w j F s u
    F₀∈spinCutAlgebra ((spinLightConeBall b i ρ:Set (Site L))ᶜ) ∧
      F₀∈spinCutAlgebra ((spinLightConeBall b x (w+1):Set (Site L))ᶜ) := by
  intro F₀
  have hC : (spinLightConeBall b i ρ:Set (Site L))⊆spinLightConeBall b i (ρ+W) := by
    intro z hz
    exact (mem_spinLightConeBall_iff_dist b i z (ρ+W)).mpr
      (((mem_spinLightConeBall_iff_dist b i z ρ).mp hz).trans_le (Nat.le_add_right _ _))
  have hS : (spinLightConeBall b x (w+1):Set (Site L))⊆spinLightConeBall b i (ρ+W) :=
    Finset.coe_subset.mpr (exterior_tilt_active_source_collar_inside_slab i x ρ w W j hx hW hJ)
  exact ⟨exterior_tilt_kept_field_central_support K g i ρ w j F s u
    (exterior_spinCut_mono (compl_subset_compl.mpr hC) hF),
    exterior_tilt_kept_field_source_support K g i x ρ w j hx F s u
      (exterior_spinCut_mono (compl_subset_compl.mpr hS) hF)⟩

/-- Before the source-local deletion, the trimmed Hamiltonian already
agrees with H on the entire test's central ball. This is the exact
input for the near-source branch of (6.5). -/
theorem exterior_tilt_slab_unremoved_field (K g : ℝ→ℝ) (i x : Site L) (ρ ℓ : ℕ)
    (F : SpinCutMatrix (Site L)) (s u : ℝ)
    (hFar : (tfimCutGraph L b).dist i x+ℓ≤ρ)
    (hF : F∈spinCutAlgebra ((spinLightConeBall b i ρ:Set (Site L))ᶜ)) :
    let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)
    let F₀ := F+∑k : CutTermLabel L b,if k∈J then 0 else
      exteriorTiltPhysicalTerm K g k s-exteriorTiltPhysicalTerm K g k u
    F₀∈spinCutAlgebra ((spinLightConeBall b x ℓ:Set (Site L))ᶜ) ∧
    exteriorTiltTrimHamiltonian J (exteriorTiltPhysicalTerm K g) F s u=
      hamiltonian L b (K u) (g u)+F₀ := by
  intro J F₀
  let A := spinCutAlgebra ((spinLightConeBall b i ρ:Set (Site L))ᶜ)
  obtain ⟨hFs,hEq⟩ := exterior_tilt_trim_initial_field J (exteriorTiltPhysicalTerm K g) F A u s
    hF (fun k hk=>exterior_tilt_cutTerm_support_in K g k s u (exterior_tilt_inactive_support hk))
  have hCut : (spinLightConeBall b x ℓ:Set (Site L))⊆spinLightConeBall b i ρ := by
    intro y hy
    have hxy := (mem_spinLightConeBall_iff_dist b x y ℓ).mp hy
    have hiy := (tfimCutGraph_reachable b i x).dist_triangle_left y
    exact (mem_spinLightConeBall_iff_dist b i y ρ).mpr (by omega)
  refine ⟨exterior_spinCut_mono (compl_subset_compl.mpr hCut) hFs,?_⟩
  change _ = (∑ k : CutTermLabel L b,cutTermMatrix (K u) (g u) k) + F₀ at hEq
  rw [exterior_all_term_labels L b (K u) (g u)] at hEq
  exact hEq

end TFIMCKG
