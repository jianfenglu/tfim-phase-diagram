module

public import TFIMCKG.NewResults.Erasure.Box
public import TFIMCKG.NewResults.Erasure.Whole

/-! Regional erasure in Appendix L.2.3, L5792–5801.
Use the true marginal of the full Gibbs state at every prefix and charge
all crossing bonds, including those crossing the outer edge of the box.
This puts the final exterior factor directly to the left of the full root. -/

public section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder ContinuousFunctionalCalculus

variable {L m r : ℕ} {K g : ℝ}

theorem erasure_box_cost (hm : 0 < m) (b : Boundary)
    (hsmall : 10 * max |K| |g| * |(2 * (m : ℝ))⁻¹| ≤ 1/2)
    (i : Site L) (hr : 0 < r) (k : ℕ) (F : SpinCutMatrix (Site L)) :
    let s := (2 * (m : ℝ))⁻¹
    let σ := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let P := rodBoxInterior b i r ∩ erasureSites L k
    schattenEven m (spinPrefix P σ F * σ ^ s) ≤
      schattenEven m (F * σ ^ s) * Real.exp (1152 * |K| * r * s) := by
  intro s σ P
  refine (erasure_prefix_cost hm b hsmall P F).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (schattenEven_nonneg _ _))
  have he : ((spinCrossingBonds (bonds L b) P).card : ℝ) ≤ 48*r := by
    exact_mod_cast card_spinCrossingBonds_rodBoxInterior_le b i hr k
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ 24 * |K| by positivity)).trans_eq (by ring)

private theorem erasure_box_step (hm : 0 < m) (b : Boundary)
    (hsmall : 10 * max |K| |g| * |(2 * (m : ℝ))⁻¹| ≤ 1/2)
    (i : Site L) (hr : 0 < r) {k : ℕ} (hk : k < L*L)
    (hj : finProdFinEquiv.symm ⟨k,hk⟩ ∈ rodBoxInterior b i r) (F : SpinCutMatrix (Site L)) :
    let s := (2 * (m : ℝ))⁻¹
    let σ := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let P := fun l => rodBoxInterior b i r ∩ erasureSites L l
    let j := finProdFinEquiv.symm ⟨k,hk⟩
    schattenEven m ((spinPrefix (P k) σ F - spinPrefix (P (k+1)) σ F) * σ ^ s) ≤
      2 * schattenEven m ((F - pauliSiteAverage j F) * σ ^ s) *
        Real.exp (1152 * |K| * r * s) := by
  intro s σ P j
  let G := pauliSiteAverage j F
  have hj' : j ∉ P k := fun h => erasureSites_next_notMem hk (Finset.mem_inter.mp h).2
  have he : spinPrefix (P (k+1)) σ G = spinPrefix (P k) σ G := by
    unfold P
    rw [erasureSites_succ hk, Finset.inter_insert_of_mem hj]
    exact spinPrefix_insert_pauliSiteAverage _ j hj' σ F
  have he' : spinPrefix (P k) σ F - spinPrefix (P (k+1)) σ F =
      spinPrefix (P k) σ (F-G) - spinPrefix (P (k+1)) σ (F-G) := by
    rw [spinPrefix_sub, spinPrefix_sub, he, sub_sub_sub_cancel_right]
  rw [he', sub_mul, sub_eq_add_neg, mul_assoc, two_mul]
  refine (schattenEven_add_le hm _ _).trans ?_
  rw [schattenEven_neg]
  exact add_le_add (erasure_box_cost hm b hsmall i hr k (F-G))
    (erasure_box_cost hm b hsmall i hr (k+1) (F-G))

/-- Count only active sites. A row step outside the interior changes
neither the prefix nor the error, even in a clipped square. -/
theorem erasure_box_telescope (hm : 0 < m) (b : Boundary)
    (hsmall : 10 * max |K| |g| * |(2 * (m : ℝ))⁻¹| ≤ 1/2)
    (i : Site L) (hr : 0 < r) (F : SpinCutMatrix (Site L)) {D : ℝ}
    (hD : ∀ j : Site L × Fin 3,
      let T := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix ^ ((2 * (m : ℝ))⁻¹)
      let A := pauliProposals L j
      schattenEven m ((A*F - F*A)*T) ≤ D) :
    let s := (2 * (m : ℝ))⁻¹
    let σ := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let S := rodBoxInterior b i r
    schattenEven m ((F - spinPrefix S σ F) * σ ^ s) ≤
      S.card * (2 * (1/4 * (3*D)) * Real.exp (1152 * |K| * r * s)) := by
  intro s σ S
  let P := fun k => S ∩ erasureSites L k
  let U := fun k => spinPrefix (P k) σ F
  let C := 2 * (1/4 * (3*D)) * Real.exp (1152 * |K| * r * s)
  let T := σ ^ s
  have htw (j : Site L) : schattenEven m ((F - pauliSiteAverage j F) * T) ≤ 1/4 * (3*D) := by
    refine (schattenEven_sub_pauliSiteAverage_le hm j F T).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Fin.sum_univ_three, show 3*D = D + D + D by ring]
    exact add_le_add (add_le_add (hD (j,0)) (hD (j,1))) (hD (j,2))
  have hp (k : ℕ) (hk : k ≤ L*L) :
      schattenEven m ((F-U k)*T) ≤ ((P k).card : ℝ)*C := by
    induction k with
    | zero =>
      have h0 : P 0 = ∅ := by simp [P]
      have he : U 0 = F := by
        unfold U
        rw [h0, spinPrefix_empty _ _ (gibbsDensity _ (hamiltonian_isHermitian L b K g)).trace_one]
      rw [he, sub_self, zero_mul, h0]
      simp [schattenEven, zero_pow hm.ne']
      exact le_of_eq (Real.zero_rpow (by positivity))
    | succ k ih =>
      have hk' : k < L*L := hk
      specialize ih hk'.le
      let j := finProdFinEquiv.symm ⟨k,hk'⟩
      have he : P (k+1) = S ∩ insert j (erasureSites L k) := by
        unfold P
        rw [erasureSites_succ hk']
      by_cases hj : j ∈ S
      · have hstep : schattenEven m ((U k - U (k+1)) * T) ≤ C := by
          refine (erasure_box_step hm b hsmall i hr hk' hj F).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (htw j) (by norm_num))
            (Real.exp_pos _).le
        have hcard : (P (k+1)).card = (P k).card + 1 := by
          rw [he, Finset.inter_insert_of_mem hj, Finset.card_insert_of_notMem]
          exact fun h => erasureSites_next_notMem hk' (Finset.mem_inter.mp h).2
        rw [show F - U (k+1) = (F - U k) + (U k - U (k+1)) by abel,
          add_mul, hcard, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact (schattenEven_add_le hm _ _).trans (add_le_add ih hstep)
      · have he' : P (k+1) = P k := by rw [he, Finset.inter_insert_of_notMem hj]
        unfold U
        rw [he']
        exact ih
  have h := hp (L*L) le_rfl
  have e : P (L*L) = S := by simp [P]
  unfold U at h
  rw [e] at h
  exact h

private theorem box_error_budget (r : ℕ) {u q v : ℝ}
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hv : 0 ≤ v) :
    ((2:ℝ)*r)^2 * (2 * (1/4 * (3*(u*q))) * Real.exp (v*r)) ≤
      Real.exp ((2 + 6*u + v) * (r+1)) * q := by
  have hr : (r:ℝ) ≤ Real.exp r := by linarith only [Real.add_one_le_exp (r:ℝ)]
  have hs : (r:ℝ)^2 ≤ Real.exp (2*r) := by
    rw [two_mul, Real.exp_add, sq]
    exact mul_self_le_mul_self (by positivity) hr
  have he : 6*u ≤ Real.exp (6*u) := by linarith only [Real.add_one_le_exp (6*u)]
  have hl : 2*(r:ℝ) + 6*u + v*r ≤ (2 + 6*u + v) * (r+1) := by
    nlinarith only [mul_nonneg hu (Nat.cast_nonneg (α := ℝ) r), hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl) hq)
  rw [Real.exp_add, Real.exp_add]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hs he (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le) hq using 1
  ring

/-- Both bounds in (L.4) with one constant for every physical square.
The final approximation U can be non-Hermitian. -/
theorem erasure_box_control (hm : 0 < m) (b : Boundary)
    (hsmall : 10 * max |K| |g| * |(2 * (m : ℝ))⁻¹| ≤ 1/2)
    (i : Site L) (hr : 0 < r) (Y : SpinCutMatrix (Site L)) (hy : Y.PosSemidef)
    (hn : ‖gaussianVectorizeEquiv _ Y‖ = 1) {A : ℝ} (hA : 0 < A)
    (hd : shortRootDefect L b K g m Y ≤
      A * gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y) :
    let s := (2 * (m : ℝ))⁻¹
    let σ := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let R := (Y^2)^s
    let U := spinPrefix (rodBoxInterior b i r) σ (R*σ^(-s)) * σ^s
    let q := gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y
    let C := 2 + 6*A^s + 1152 * |K| * s
    schattenEven m (R-U) ≤ Real.exp (C * (r+1)) * q^s ∧
      schattenEven m U ≤ Real.exp (C * (r+1)) := by
  intro s σ R U q C
  let F := R * σ^(-s)
  let v := 1152 * |K| * s
  have hs : 0 < s := by unfold s; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hq : 0 ≤ q := gaussianParentForm_nonneg _ _ _
  have hinv : σ^(-s) * σ^s = 1 :=
    CFC.rpow_neg_mul_rpow s (gibbsDensity _ (hamiltonian_isHermitian L b K g)).posDef.isStrictlyPositive
  have hF : F * σ^s = R := by unfold F; rw [mul_assoc, hinv, mul_one]
  have he : 1152 * |K| * r * s = v * r := by unfold v; ring
  constructor
  · have h := erasure_box_telescope hm b hsmall i hr F (erasure_commutator_le hm b K g Y hA hd)
    dsimp only at h
    rw [sub_mul, hF, he] at h
    have hcard : ((rodBoxInterior b i r).card : ℝ) ≤ ((2:ℝ)*r)^2 := by
      exact_mod_cast card_rodBoxInterior_le b i r
    apply h.trans
    apply le_trans (mul_le_mul_of_nonneg_right hcard _)
    · exact box_error_budget r (Real.rpow_nonneg hA.le s) (Real.rpow_nonneg hq s) hv
    · positivity
  · have h := erasure_box_cost hm b hsmall i hr (L*L) F
    dsimp only at h
    rw [erasureSites_full, Finset.inter_univ, hF, he,
      (schattenEven_unit_root hy hn hm).2, one_mul] at h
    apply h.trans
    apply Real.exp_le_exp.mpr
    change v*r ≤ (2 + 6*A^s + v) * (r+1)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hv).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

end TFIMCKG
