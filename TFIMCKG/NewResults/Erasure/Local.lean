module

public import TFIMCKG.NewResults.Erasure.Factor
import TFIMCKG.NewResults.Interpolation.Filtered

/-! Perimeter-cost replacement (L.4) including the seam identity
used in L5823–5825. The open boxes include clipped squares and the
entire physical system at radius L. -/

public section
namespace TFIMCKG
open NormedSpace
open scoped Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
  ContinuousFunctionalCalculus

theorem rodBoxInterior_full {L : ℕ} (b : Boundary) (i : Site L) :
    rodBoxInterior b i L = Finset.univ := by
  have h (x y : Fin L) : disorderedCoordinateDistance b x y < L := by
    cases b <;> simp only [disorderedCoordinateDistance, Nat.dist, min_lt_iff] <;> omega
  exact Finset.eq_univ_of_forall fun _ => mem_rodBoxInterior.mpr (max_lt (h _ _) (h _ _))

/-- A common constant bounds both errors before the state, site and
radius are chosen. The two factorizations use the same replacement U. -/
theorem tfim_boxErasure (K g : ℝ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
    ∀ Y : SpinCutMatrix (Site L), Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
    ∀ (i : Site L) (r : ℕ),
      let s := (2 * (m : ℝ))⁻¹
      let S := rodBoxInterior b i r
      let Q := hamiltonian L b K g
      let Q₀ := Q - ∑ e ∈ spinCrossingBonds (bonds L b) S, cutBondTerm K e
      let θ := (gibbsDensity _ (regionalCompressedHamiltonian_hermitian b K g S)).matrix
      let q := gaussianParentForm Q (pauliProposals L) Y
      ∃ (U : SpinCutMatrix (Site L)) (T V : SpinCutMatrix (SpinOutside S)),
        U = exteriorRegisterReindex (spinRegisterSplit S).symm ((θ^s) ⊗ₖ T) *
          (exp (s • Q₀) * exp ((-s) • Q)) ∧
        U * exp (s • Q) = spinEmbedExterior S V ∧
        schattenEven m ((Y^2)^s - U) ≤ Real.exp (C * (r+1)) * q^s ∧
        schattenEven m U ≤ Real.exp (C * (r+1)) := by
  obtain ⟨m₁, h₁⟩ := tfim_shortRootEstimate K g
  obtain ⟨n, hn⟩ := exists_nat_gt (10 * max |K| |g|)
  refine ⟨max n m₁, fun m hle hm => ?_⟩
  let s := (2 * (m:ℝ))⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hsmall : 10 * max |K| |g| * |s| ≤ 1/2 := by
    have hnm : (n:ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_left _ _) hle : n ≤ m)
    rw [abs_of_pos hs]
    unfold s
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨A, hA, hd⟩ := h₁ m (le_trans (le_max_right _ _) hle) hm
  let C := 2 + 6*A^s + 1152 * |K| * s
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro L b hb Y hy hY i r _ S Q Q₀ θ q
  have hQ := hamiltonian_isHermitian L b K g
  let σ := (gibbsDensity Q hQ).matrix
  let R := (Y^2)^s
  let F := R * σ^(-s)
  let U := spinPrefix S σ F * σ^s
  obtain ⟨V,hV⟩ := erasure_exterior_seam Q hQ S F s
  obtain ⟨T,hT⟩ := erasure_seam_to_cut b K g s S U V hV
  refine ⟨U,T,V,hT,hV,?_⟩
  rcases r.eq_zero_or_pos with hr|hr
  · have hS : S = ∅ := by simp [S, hr, rodBoxInterior]
    have hU : U = R := by
      unfold U
      rw [hS, spinPrefix_empty _ _ (gibbsDensity _ hQ).trace_one]
      unfold F
      rw [mul_assoc, CFC.rpow_neg_mul_rpow s (gibbsDensity _ hQ).posDef.isStrictlyPositive,
        mul_one]
    have hq : 0 ≤ q := gaussianParentForm_nonneg _ _ _
    have h0 : schattenEven m (0 : SpinCutMatrix (Site L)) = 0 := by
      simp [schattenEven, zero_pow hm.ne']
      exact Real.zero_rpow (by positivity)
    rw [hU, show (Y^2)^((2 * (m:ℝ))⁻¹) = R from rfl, sub_self, h0,
      show schattenEven m R = 1 from (schattenEven_unit_root hy hY hm).2]
    exact ⟨by positivity, Real.one_le_exp (by positivity)⟩
  · exact erasure_box_control hm b hsmall i hr Y hy hY hA (hd L b hb Y hy hY)

end TFIMCKG
