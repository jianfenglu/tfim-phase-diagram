module
public import TFIMCKG.SpinCutPropagation
public import TFIMCKG.SpinBallGrowth
/-! Finite-region physical light cones, with prefactor proportional to the
number of Hamiltonian terms meeting the source and not the total volume. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Interval
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- Static support of an arbitrary multi-site source is charged only through
the interaction terms meeting it. Distances may be shifted by a core radius. -/
theorem spinComm_exp_lightCone_region (active : Finset τ) (supp : τ → Finset ι)
    (D : τ → SpinCutMatrix ι) (S : Finset ι) (B : SpinCutMatrix ι)
    (hsupp : ∀ i, D i ∈ spinCutAlgebra (supp i : Set ι)) (hD : ∀ i, (D i).IsHermitian)
    (hB : B ∈ spinCutAlgebra (S : Set ι))
    (M : ℝ) (hM : 0 ≤ M) (hn : ∀ i, ‖D i‖ ≤ M)
    (deg : ℕ) (hdeg : ∀ j, (Finset.univ.filter fun i => j ∈ spinTouch active supp i).card ≤ deg)
    (d : τ → ℝ) (hd0 : ∀ i, ¬ Disjoint (supp i) S → d i ≤ 0)
    (hstep : ∀ i j, j ∈ spinTouch active supp i → d i ≤ d j + 1)
    (μ : ℝ) (hμ : 0 ≤ μ) (t : ℝ) (C : Finset τ) (r : ℝ) (hfar : ∀ i ∈ C, r ≤ d i) :
    (∑ i ∈ C, lightConeComm (spinActiveHamiltonian active D) (D i) B t) ≤
      ((Finset.univ.filter fun j => ¬ Disjoint (supp j) S).card : ℝ) * (2*M*‖B‖) *
        Real.exp ((deg*(2*M)*Real.exp μ)*|t| - μ*r) := by
  classical
  let N := spinTouch active supp
  let w := fun i => Real.exp (μ * d i)
  let v : ℝ := deg*(2*M)*Real.exp μ
  have hw (i : τ) : 0 < w i := Real.exp_pos _
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hcol (j : τ) : (∑ i, if j ∈ N i then w i * (2*‖D i‖) else 0) ≤ v*w j := by
    let C := Finset.univ.filter (fun i => j ∈ N i)
    rw [← Finset.sum_filter]
    change (∑ i ∈ C, w i * (2*‖D i‖)) ≤ _
    have hc (i : τ) (hi : i ∈ C) : w i ≤ w j * Real.exp μ := by
      rw [show w j * Real.exp μ = Real.exp (μ*(d j+1)) by simp [w, mul_add, Real.exp_add] ]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hstep i j (Finset.mem_filter.mp hi).2) hμ)
    calc
      _ ≤ ∑ _i ∈ C, ((w j*Real.exp μ)*(2*M)) := Finset.sum_le_sum fun i hi =>
        mul_le_mul (hc i hi) (mul_le_mul_of_nonneg_left (hn i) (by norm_num)) (by positivity)
          (mul_nonneg (hw j).le (Real.exp_pos _).le)
      _ = (C.card : ℝ) * ((w j*Real.exp μ)*(2*M)) := by simp
      _ ≤ (deg : ℝ) * ((w j*Real.exp μ)*(2*M)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg j)) (by dsimp [w]; positivity)
      _ = _ := by dsimp [v]; ring
  have hall := spinComm_weighted active supp D B hsupp hD w (fun j => (hw j).le) v hv hcol t
  have hm (j : τ) : w j*‖D j * B - B*D j‖ ≤ if ¬ Disjoint (supp j) S then 2*M*‖B‖ else 0 := by
    by_cases hj : ¬ Disjoint (supp j) S
    · simp only [ite_eq_left hj]
      apply (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hμ (hd0 j hj)))).trans
      calc
        _ ≤ _ := norm_sub_le _ _
        _ ≤ ‖D j‖*‖B‖ + ‖B‖*‖D j‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2*‖D j‖*‖B‖ := by ring
        _ ≤ _ := by gcongr; exact hn j
    · have hcom := commute_of_spinCutAlgebra_disjoint (Finset.disjoint_coe.mpr (not_not.mp hj))
          (hsupp j) hB
      simp [ite_eq_right hj, hcom.eq]
  have hsource := Finset.sum_le_sum (s := Finset.univ) fun j _ => hm j
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsource
  have hfarSum : Real.exp (μ*r) * (∑ i ∈ C, lightConeComm (spinActiveHamiltonian active D) (D i) B t)
      ≤ ∑ i, w i * lightConeComm (spinActiveHamiltonian active D) (D i) B t := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ C, w i * lightConeComm (spinActiveHamiltonian active D) (D i) B t :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hfar i hi) hμ)) (norm_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        (fun i _ _ => mul_nonneg (hw i).le (norm_nonneg _))
  apply (le_of_mul_le_mul_left ?_ (Real.exp_pos (μ*r)))
  calc
    _ ≤ _ := hfarSum.trans hall
    _ ≤ _ := mul_le_mul_of_nonneg_right hsource (Real.exp_pos _).le
    _ = _ := by
      dsimp [v]
      rw [Real.exp_sub]
      field_simp

theorem tfim_incident_region_card {L : ℕ} (b : Boundary) (S : Finset (Site L)) :
    ((Finset.univ : Finset (CutTermLabel L b)).filter (fun i => ¬ Disjoint (cutTermSupport i) S)).card ≤ 5*S.card := by
  classical
  let F (x : Site L) := (Finset.univ : Finset (CutTermLabel L b)).filter (fun i => x ∈ cutTermSupport i)
  have hin : Finset.univ.filter (fun i => ¬ Disjoint (cutTermSupport (L:=L) (b:=b) i) S) ⊆ S.biUnion F := by
    intro i hi
    obtain ⟨x,hx,hs⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨x,hs,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  calc
    _ ≤ (S.biUnion F).card := Finset.card_le_card hin
    _ ≤ ∑ x ∈ S, (F x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, 5 := Finset.sum_le_sum fun x _ => card_cutTermLabel_incident b x
    _ = _ := by simp [mul_comm]

private theorem region_abs_le_of_between {s t : ℝ} (hs : s ∈ uIcc 0 t) : |s| ≤ |t| := by
  rcases mem_uIcc.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simpa only [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)] using h1
  · simpa only [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1)] using neg_le_neg h0

/-- Joint exponential propagation for any source with finite support W. -/
theorem tfim_region_realTimeCut_exp_of_distance {L : ℕ} (b : Boundary) (K g : ℝ)
    (S : Finset (Site L)) (W : Finset (Site L)) (hWS : W ⊆ S) (A : SpinCutMatrix (Site L))
    (hA : A ∈ spinCutAlgebra (W : Set (Site L)))
    (d : CutTermLabel L b → ℝ)
    (hd0 : ∀ i, ¬Disjoint (cutTermSupport i) W → d i ≤ 0)
    (hstep : ∀ i j, ¬Disjoint (cutTermSupport i) (cutTermSupport j) → d i ≤ d j + 1)
    (r : ℝ) (hfar : ∀ i ∈ cutCrossingLabels b S, r ≤ d i)
    (μ : ℝ) (hμ : 0 ≤ μ) (t : ℝ) :
    let M := max |K| |g|
    let v := (10:ℝ)*(2*M)*Real.exp μ
    ‖heisenbergTime (hamiltonian L b K g) A t -
      heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) A t‖ ≤
      |t| * ((5*(W.card:ℝ))*(2*M*‖A‖)*Real.exp (v*|t| - μ*r)) := by
  intro M v
  have hM : 0 ≤ M := (abs_nonneg K).trans (le_max_left _ _)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hregion : A ∈ spinCutAlgebra (S : Set _) := by
    apply Algebra.adjoin_mono (s := {P | ∃ y ∈ (W : Set (Site L)), P = pauliX y ∨ P = pauliZ y})
      _ hA
    rintro P ⟨y, hy, hP⟩
    exact ⟨y, hWS hy, hP⟩
  apply norm_tfim_realTimeCut_le_crossing_joint L b K g S A hregion
  intro s hs
  have hdeg (j : CutTermLabel L b) : (Finset.univ.filter
      (fun i => j ∈ spinTouch (cutActiveLabels b S) cutTermSupport i)).card ≤ 10 := by
    apply le_trans (Finset.card_le_card _) (card_cutTerm_overlap_le_ten j)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2⟩
  have h := spinComm_exp_lightCone_region (cutActiveLabels b S) cutTermSupport (cutTermMatrix K g) W A
    (cutTerm_mem_support K g) (cutTerm_isHermitian K g) hA M hM (cutTerm_norm_le K g)
    10 hdeg d hd0 (fun i j hj => hstep i j (Finset.mem_filter.mp hj).2)
    μ hμ s (cutCrossingLabels b S) r hfar
  rw [activeHamiltonian_eq_interior, sum_cutCrossingLabels b S
    (fun X => lightConeComm (spinInteriorHamiltonian (bonds L b) S K g) X A s)] at h
  apply h.trans
  have hcoef : (((Finset.univ : Finset (CutTermLabel L b)).filter fun j => ¬Disjoint (cutTermSupport j) W).card : ℝ) ≤ 5*(W.card:ℝ) := by
    exact_mod_cast tfim_incident_region_card b W
  have htime : v*|s| ≤ v*|t| := mul_le_mul_of_nonneg_left (region_abs_le_of_between hs) hv
  norm_num only [Nat.cast_ofNat] at *
  exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity))
    (Real.exp_le_exp.mpr (sub_le_sub_right htime _)) (Real.exp_pos _).le (by positivity)

theorem cutCappedDist_le_dist {L : ℕ} (b : Boundary) (x y : Site L) (r : ℕ) :
    cutCappedDist L b x y r ≤ (tfimCutGraph L b).dist x y := by
  have he := SimpleGraph.edist_ne_top_iff_reachable.mpr (tfimCutGraph_reachable b x y)
  have h : (tfimCutGraph L b).edist x y = ((tfimCutGraph L b).dist x y : ℕ∞) :=
    (ENat.natCast_toNat he).symm
  rw [cutCappedDist,h]
  by_cases h : r ≤ (tfimCutGraph L b).dist x y
  · rw [min_eq_left (by exact_mod_cast h),ENat.toNat_natCast]; exact h
  · rw [min_eq_right (by exact_mod_cast (le_of_not_ge h)),ENat.toNat_natCast]

/-- Physical multi-site cut at concentric balls. The source can be any
operator in its local algebra, not only a tensor product or a Pauli word.
Both the size and the spatial offset of the source are explicit. -/
theorem tfim_region_realTimeCut_ball (L : ℕ) (b : Boundary) (K g : ℝ) (x : Site L)
    (ℓ r : ℕ) (hℓr : ℓ ≤ r) (W : Finset (Site L)) (hW : W ⊆ spinLightConeBall b x ℓ)
    (A : SpinCutMatrix (Site L)) (hA : A ∈ spinCutAlgebra (W : Set _)) (t : ℝ) :
    let M := max |K| |g|
    let S := spinLightConeBall b x r
    ‖heisenbergTime (hamiltonian L b K g) A t -
      heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) A t‖ ≤
      ((2+10*(W.card:ℝ)*M)*‖A‖) *
        min 1 (Real.exp (-((r:ℝ)-1-(ℓ:ℝ)) + (1+20*M*Real.exp 1)*|t|)) := by
  intro M S
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  have hWS : W ⊆ S := by
    intro y hy
    apply (mem_spinLightConeBall_iff_dist b x y r).mpr
    exact ((mem_spinLightConeBall_iff_dist b x y ℓ).mp (hW hy)).trans_le hℓr
  let d (i : CutTermLabel L b) := (cutTermDistance x r i:ℝ)-(ℓ:ℝ)
  have h0 (i : CutTermLabel L b) (hi : ¬Disjoint (cutTermSupport i) W) : d i ≤ 0 := by
    obtain ⟨y,hy,hyW⟩ := Finset.not_disjoint_iff.mp hi
    apply sub_nonpos.mpr
    have hh : cutTermDistance x r i ≤ cutCappedDist L b x y r := Finset.inf'_le _ hy
    exact_mod_cast (hh.trans (cutCappedDist_le_dist b x y r)).trans
      ((mem_spinLightConeBall_iff_dist b x y ℓ).mp (hW hyW)).le
  have hstep (i j : CutTermLabel L b) (h : ¬Disjoint (cutTermSupport i) (cutTermSupport j)) :
      d i ≤ d j+1 := by
    have hh : (cutTermDistance x r i:ℝ) ≤ (cutTermDistance x r j:ℝ)+1 := by
      exact_mod_cast cutTermDistance_step x r i j h
    dsimp [d]; linarith
  have hfar : ∀ j ∈ cutCrossingLabels b S, (r:ℝ)-1-(ℓ:ℝ) ≤ d j := by
    intro j hj
    cases j with
    | inl y => exact False.elim (Finset.notMem_empty _ (Finset.inl_mem_disjSum.mp hj))
    | inr e =>
      have hcross := Finset.mem_subtype.mp (Finset.inr_mem_disjSum.mp hj)
      have he := cutTermDistance_ge_crossing b x r e.2 hcross
      apply sub_le_sub_right
      exact sub_le_iff_le_add.mpr (by exact_mod_cast he)
  have hraw := tfim_region_realTimeCut_exp_of_distance b K g S W hWS A hA d h0 hstep
    ((r:ℝ)-1-(ℓ:ℝ)) hfar 1 zero_le_one t
  have hshort : ‖heisenbergTime (hamiltonian L b K g) A t -
      heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) A t‖ ≤ 2*‖A‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_heisenbergTime_spectral _ _ (hamiltonian_isHermitian _ _ _ _),
      norm_heisenbergTime_spectral _ _ (isHermitian_spinInteriorHamiltonian _ _ _ _)]
    linarith
  let D := (2+10*(W.card:ℝ)*M)*‖A‖
  have hD : 0≤D := by dsimp [D]; positivity
  rw [mul_min_of_nonneg _ _ hD,mul_one]
  have he : 2*‖A‖ ≤ D := by dsimp [D]; nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg W.card) hM) (norm_nonneg A)]
  apply le_min (hshort.trans he)
  let v := (10:ℝ)*(2*M)*Real.exp 1
  have hcoef : (5*(W.card:ℝ))*(2*M*‖A‖) ≤ D := by dsimp [D]; linarith [norm_nonneg A]
  change _ ≤ |t| * ((5*(W.card:ℝ))*(2*M*‖A‖)* Real.exp (v*|t| - 1*((r:ℝ)-1-(ℓ:ℝ)))) at hraw
  refine hraw.trans ?_
  calc
    _ ≤ Real.exp |t| * (D*Real.exp (v*|t|-1*((r:ℝ)-1-(ℓ:ℝ)))) := by
      apply mul_le_mul
      · linarith [Real.add_one_le_exp |t|]
      · exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      · positivity
      · exact (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 2; dsimp only [v]; ring

end TFIMCKG
