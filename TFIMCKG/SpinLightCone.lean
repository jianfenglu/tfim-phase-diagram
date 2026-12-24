module

public import TFIMCKG.SpinCutSupport
public import TFIMCKG.RealTimeLightCone

/-! # A spin-algebra Lieb–Robinson bound

The probe list is allowed to be larger than the terms in the Hamiltonian.
In particular, an omitted bond crossing a cut is still an admissible probe.
The hypotheses controlling the propagation rate are static incidence counts,
interaction norms and the variation of the distance across overlapping supports.
There is no assumed decay of a dynamical commutator. -/

@[expose] public noncomputable section

namespace TFIMCKG
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- The Hamiltonian on a specified list of active interaction labels. -/
def spinActiveHamiltonian (active : Finset τ) (D : τ → SpinCutMatrix ι) :
    SpinCutMatrix ι := ∑ j ∈ active, D j

/-- Active Hamiltonian terms overlapping the probe `i`. -/
def spinTouch (active : Finset τ) (supp : τ → Finset ι) (i : τ) : Finset τ :=
  active.filter fun j => ¬ Disjoint (supp i) (supp j)

/-- Removing all terms that touch a probe really gives a generator commuting
with that probe, as opposed to assuming this as a dynamical premise. -/
theorem spinComm_weighted_nonneg_time (active : Finset τ) (supp : τ → Finset ι)
    (D : τ → SpinCutMatrix ι) (B : SpinCutMatrix ι)
    (hsupp : ∀ i, D i ∈ spinCutAlgebra (supp i : Set ι)) (hD : ∀ i, (D i).IsHermitian)
    (w : τ → ℝ) (hw : ∀ i, 0 ≤ w i) (v : ℝ) (hv : 0 ≤ v)
    (hcol : ∀ j, (∑ i, if j ∈ spinTouch active supp i then w i * (2*‖D i‖) else 0) ≤ v*w j)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, w i * lightConeComm (spinActiveHamiltonian active D) (D i) B t) ≤
      (∑ i, w i * ‖D i * B - B * D i‖) * Real.exp (v*t) := by
  let N := spinTouch active supp
  let F := fun i => active.filter (fun j => ¬ ¬ Disjoint (supp i) (supp j))
  let G := fun i => ∑ j ∈ F i, D j
  have hg (i : τ) : (G i).IsHermitian := isSelfAdjoint_sum (F i) fun j _ => hD j
  have hcomm (i : τ) : Commute (D i) (G i) := by
    apply Commute.sum_right
    intro j hj
    have hd : Disjoint (supp i) (supp j) := Classical.not_not.mp (Finset.mem_filter.mp hj).2
    exact commute_of_spinCutAlgebra_disjoint (Finset.disjoint_coe.mpr hd) (hsupp _) (hsupp _)
  have hsplit (i : τ) : spinActiveHamiltonian active D - G i = ∑ j ∈ N i, D j := by
    unfold spinActiveHamiltonian
    rw [← Finset.sum_filter_add_sum_filter_not active (fun j => ¬ Disjoint (supp i) (supp j))]
    exact add_sub_cancel_right _ _
  exact lightConeComm_weighted _ B D G N hg hcomm hsplit w hw v hv hcol ht

private theorem lightCone_neg_time (H A B : SpinCutMatrix ι) (s : ℝ) :
    lightConeComm (-H) (-A) B s = lightConeComm H A B (-s) := by
  simp only [lightConeComm, heisenbergTime, smul_neg, Complex.ofReal_neg,
    mul_neg, neg_mul, neg_neg, ← neg_smul, neg_sub_neg, norm_sub_rev]

/-- Signed real times, including the negative-time Gaussian Fourier tail. -/
theorem spinComm_weighted (active : Finset τ) (supp : τ → Finset ι)
    (D : τ → SpinCutMatrix ι) (B : SpinCutMatrix ι)
    (hsupp : ∀ i, D i ∈ spinCutAlgebra (supp i : Set ι)) (hD : ∀ i, (D i).IsHermitian)
    (w : τ → ℝ) (hw : ∀ i, 0 ≤ w i) (v : ℝ) (hv : 0 ≤ v)
    (hcol : ∀ j, (∑ i, if j ∈ spinTouch active supp i then w i * (2*‖D i‖) else 0) ≤ v*w j)
    (t : ℝ) :
    (∑ i, w i * lightConeComm (spinActiveHamiltonian active D) (D i) B t) ≤
      (∑ i, w i * ‖D i * B - B * D i‖) * Real.exp (v*|t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact spinComm_weighted_nonneg_time active supp D B hsupp hD w hw v hv hcol ht
  · have he : spinActiveHamiltonian active (fun i => -D i) = -(spinActiveHamiltonian active D) := by
      simp [spinActiveHamiltonian]
    have hn := spinComm_weighted_nonneg_time active supp (fun i => -D i) B
      (fun i => (spinCutAlgebra (supp i : Set ι)).neg_mem (hsupp i)) (fun i => (hD i).neg) w hw v hv
      (fun j => by simpa using hcol j) (neg_nonneg.mpr ht)
    simpa only [he, lightCone_neg_time, neg_neg, mul_neg, neg_mul, neg_sub_neg, norm_sub_rev,
      abs_of_nonpos ht] using hn

/-- Explicit volume-independent exponential commutator estimate. A probe on
labels of distance `r` from the source costs `exp (-μ r)`; the time factor is
`exp (deg * 2M * exp μ * |t|)`. The prefactor charges only labels actually
incident to the source site. This includes inactive crossing-bond probes. -/
theorem spinComm_exp_lightCone_set (active : Finset τ) (supp : τ → Finset ι)
    (D : τ → SpinCutMatrix ι) (x : ι) (B : SpinCutMatrix ι)
    (hsupp : ∀ i, D i ∈ spinCutAlgebra (supp i : Set ι)) (hD : ∀ i, (D i).IsHermitian)
    (hB : B ∈ spinCutAlgebra ({x} : Set ι))
    (M : ℝ) (hM : 0 ≤ M) (hn : ∀ i, ‖D i‖ ≤ M)
    (deg : ℕ) (hdeg : ∀ j, (Finset.univ.filter fun i => j ∈ spinTouch active supp i).card ≤ deg)
    (d : τ → ℝ) (hd0 : ∀ i, x ∈ supp i → d i = 0)
    (hstep : ∀ i j, j ∈ spinTouch active supp i → d i ≤ d j + 1)
    (μ : ℝ) (hμ : 0 ≤ μ) (t : ℝ) (C : Finset τ) (r : ℝ) (hfar : ∀ i ∈ C, r ≤ d i) :
    (∑ i ∈ C, lightConeComm (spinActiveHamiltonian active D) (D i) B t) ≤
      ((Finset.univ.filter fun j => x ∈ supp j).card : ℝ) * (2*M*‖B‖) *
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
      rw [show w j * Real.exp μ = Real.exp (μ*(d j+1)) by simp [w, mul_add, Real.exp_add]]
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
  have hm (j : τ) : w j*‖D j * B - B*D j‖ ≤ if x ∈ supp j then 2*M*‖B‖ else 0 := by
    by_cases hj : x ∈ supp j
    · simp only [ite_eq_left hj]
      rw [show w j = 1 by simp [w, hd0 j hj], one_mul]
      calc
        _ ≤ _ := norm_sub_le _ _
        _ ≤ ‖D j‖*‖B‖ + ‖B‖*‖D j‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2*‖D j‖*‖B‖ := by ring
        _ ≤ _ := by gcongr; exact hn j
    · have hcom := commute_of_spinCutAlgebra_disjoint (Set.disjoint_singleton_right.mpr hj)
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

/-- Joint-in-time cut reduction. Unlike a sum of time-suprema, this uses
only a common bound on the sum of crossing commutators at each instant.
Consequently the weighted light-cone theorem can be applied to the entire
boundary without paying its cardinality. -/
theorem norm_tfim_realTimeCut_le_crossing_joint (L : ℕ) (b : Boundary) (K g : ℝ)
    (S : Finset (Site L)) (A : SpinCutMatrix (Site L)) (hA : A ∈ spinCutAlgebra (S : Set _))
    (t c : ℝ) (hc : ∀ s ∈ uIcc 0 t,
      (∑ e ∈ spinCrossingBonds (bonds L b) S,
        lightConeComm (spinInteriorHamiltonian (bonds L b) S K g) (cutBondTerm K e) A s) ≤ c) :
    ‖heisenbergTime (hamiltonian L b K g) A t -
        heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) A t‖ ≤ |t| * c := by
  let H := hamiltonian L b K g
  let G := spinInteriorHamiltonian (bonds L b) S K g
  let D := spinExteriorHamiltonian (bonds L b) S K g
  let E := spinCrossingBonds (bonds L b) S
  have hsplit : H - G = (∑ e ∈ E, cutBondTerm K e) + D := hamiltonian_sub_spinInterior L b K g S
  have hd : Disjoint (↑Sᶜ : Set (Site L)) (↑S : Set (Site L)) := by
    rw [Finset.coe_compl]; exact disjoint_compl_left_iff.mpr le_rfl
  have hD := spinExterior_mem (bonds L b) S K g
  have hDG : Commute D G := commute_of_spinCutAlgebra_disjoint hd hD (spinInterior_mem _ _ _ _)
  have hDA : Commute D A := commute_of_spinCutAlgebra_disjoint hd hD hA
  apply norm_realTimeCut_sub_le_abs_mul _ _ _ (hamiltonian_isHermitian L b K g)
  intro s hs
  let As := heisenbergTime G A s
  change ‖(G-H)*As - As*(G-H)‖ ≤ _
  have hAs : D * As = As * D := (commute_heisenbergTime_of_commute hDG hDA s).eq
  rw [← neg_sub H G, neg_mul, mul_neg, neg_sub_neg, norm_sub_rev, hsplit,
    add_mul, mul_add, add_sub_add_comm, hAs, sub_self, add_zero, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (hc s hs)

end TFIMCKG
