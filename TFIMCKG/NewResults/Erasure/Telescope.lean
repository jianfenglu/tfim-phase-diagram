module

public import TFIMCKG.NewResults.Erasure.Boundary

/-! A sum of one-site errors, Appendix L.2.3, L5801. Each prefix
is applied to the original input. No chain of operator costs occurs. -/

public section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder ContinuousFunctionalCalculus

variable {L m : ℕ} {K g : ℝ}

private theorem schattenEven_sub_le (hm : 0 < m) (X Y : SpinCutMatrix (Site L)) :
    schattenEven m (X-Y) ≤ schattenEven m X + schattenEven m Y := by
  simpa only [schattenEven_neg, sub_eq_add_neg] using schattenEven_add_le hm X (-Y)

theorem erasure_prefix_difference (hm : 0 < m) (b : Boundary)
    (hsmall : 10 * max |K| |g| * |(2 * (m : ℝ))⁻¹| ≤ 1/2)
    {k : ℕ} (hk : k < L*L) (F : SpinCutMatrix (Site L)) :
    let s := (2 * (m : ℝ))⁻¹
    let σ := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let i := finProdFinEquiv.symm ⟨k,hk⟩
    schattenEven m ((spinPrefix (erasureSites L k) σ F -
      spinPrefix (erasureSites L (k+1)) σ F) * σ ^ s) ≤
      2 * schattenEven m ((F - pauliSiteAverage i F) * σ ^ s) * Real.exp (384 * |K| * L * s) := by
  intro s σ i
  let G := pauliSiteAverage i F
  have he : spinPrefix (erasureSites L (k+1)) σ G =
      spinPrefix (erasureSites L k) σ G := by
    rw [erasureSites_succ hk]
    exact spinPrefix_insert_pauliSiteAverage _ i (erasureSites_next_notMem hk) σ F
  have he' : spinPrefix (erasureSites L k) σ F - spinPrefix (erasureSites L (k+1)) σ F =
      spinPrefix (erasureSites L k) σ (F-G) - spinPrefix (erasureSites L (k+1)) σ (F-G) := by
    rw [spinPrefix_sub, spinPrefix_sub, he, sub_sub_sub_cancel_right]
  rw [he', sub_mul]
  refine (schattenEven_sub_le hm _ _).trans ?_
  rw [mul_assoc, two_mul]
  exact add_le_add (erasure_row_cost hm b hsmall hk.le (F-G))
    (erasure_row_cost hm b hsmall hk (F-G))

/-- The full trace is the final prefix, and the whole path has at
most L² errors. -/
theorem erasure_telescope (hm : 0 < m) (b : Boundary)
    (hsmall : 10 * max |K| |g| * |(2 * (m : ℝ))⁻¹| ≤ 1/2)
    (F : SpinCutMatrix (Site L)) {D : ℝ}
    (hD : ∀ i : Site L × Fin 3,
      let T := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix ^ ((2 * (m : ℝ))⁻¹)
      let P := pauliProposals L i
      schattenEven m ((P*F - F*P)*T) ≤ D) :
    let s := (2 * (m : ℝ))⁻¹
    let σ := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let a := (σ * F).trace
    schattenEven m ((F - a • (1 : SpinCutMatrix (Site L))) * σ ^ s) ≤
      (L : ℝ)^2 * (2 * (1/4 * (3*D)) * Real.exp (384 * |K| * L * s)) := by
  intro s σ a
  let C := 2 * (1/4 * (3*D)) * Real.exp (384 * |K| * L * s)
  let T := σ ^ s
  let U := fun k => spinPrefix (erasureSites L k) σ F
  have hb (i : Site L) : schattenEven m ((F - pauliSiteAverage i F) * T) ≤
      1/4 * (3*D) := by
    refine (schattenEven_sub_pauliSiteAverage_le hm i F T).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Fin.sum_univ_three, show 3*D = D + D + D by ring]
    exact add_le_add (add_le_add (hD (i,0)) (hD (i,1))) (hD (i,2))
  have hstep (k : ℕ) (hk : k < L*L) :
      schattenEven m ((U k - U (k+1)) * T) ≤ C := by
    refine (erasure_prefix_difference hm b hsmall hk F).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _) (by norm_num))
      (Real.exp_pos _).le
  have hind (k : ℕ) (hk : k ≤ L*L) : schattenEven m ((F-U k)*T) ≤ (k : ℝ)*C := by
    induction k with
    | zero =>
      have hu : U 0 = F := by
        unfold U
        rw [erasureSites_zero, spinPrefix_empty _ _ (gibbsDensity _ (hamiltonian_isHermitian L b K g)).trace_one]
      rw [hu, sub_self, zero_mul, Nat.cast_zero, zero_mul]
      simp [schattenEven, zero_pow hm.ne']
      exact le_of_eq (Real.zero_rpow (by positivity))
    | succ k ih =>
      rw [show F - U (k+1) = (F - U k) + (U k - U (k+1)) by abel,
        add_mul, Nat.cast_succ, add_mul, one_mul]
      exact (schattenEven_add_le hm _ _).trans (add_le_add (ih (by omega)) (hstep k hk))
  have h := hind (L*L) le_rfl
  have he : U (L*L) = a • (1 : SpinCutMatrix (Site L)) := by
    unfold U
    rw [erasureSites_full, spinPrefix_univ]
  rw [he, Nat.cast_mul, ← sq] at h
  exact h

end TFIMCKG
