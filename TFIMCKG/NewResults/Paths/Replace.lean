module

public import TFIMCKG.NewResults.Paths.MarkBound
public import TFIMCKG.NewResults.Erasure.Local

/-! The finite variation and replacement inequalities at L5903.
One true quantum root and one family of replacements work throughout
the mesh sequence. The Gaussian energy is taken before discretization. -/

@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace Filter
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
  ContinuousFunctionalCalculus

private theorem mesh_mark_pow {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    {k : ℕ} (h : u ≤ 2 * Real.exp (c * k)) (m : ℕ) :
    u^m ≤ Real.exp (m * (1 + c) * ((k:ℝ) + 1)) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ hu (h.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) m).trans ?_
  rw [← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

private theorem mesh_replace_budget {A c u e : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (he : 0 ≤ e) {k : ℕ} (h : u ≤ 2 * Real.exp (c * k)) (m r : ℕ) :
    m * (Real.exp (A * (r+1)) * e * Real.exp (A * (r+1))^(m-1) * u^m) ≤
      Real.exp (((m:ℝ)+1) * (A + c + 2) * ((r:ℝ) + 1 + k)) * e := by
  have hm : (m:ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp m]
  have hm' := pow_le_pow_right₀ (Real.one_le_exp (show 0 ≤ A * (r+1) by positivity))
    (Nat.sub_le m 1)
  refine le_trans (b := Real.exp m * (Real.exp (A * (r+1)) * e *
    Real.exp (A * (r+1))^m * Real.exp (m * (1 + c) * ((k:ℝ)+1)))) ?_ ?_
  · exact mul_le_mul hm
      (mul_le_mul (mul_le_mul_of_nonneg_left hm' (by positivity))
        (mesh_mark_pow hc hu h m) (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [show ∀ a b c d : ℝ, a * (b * e * c * d) = (a * b * c * d) * e by intros; ring]
  refine mul_le_mul_of_nonneg_right ?_ he
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have ht : 1 ≤ (r:ℝ) + 1 + k := by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) k]
  have ht₁ : (r:ℝ) + 1 ≤ r + 1 + (k:ℝ) := by simp
  have ht₂ : (k:ℝ) + 1 ≤ r + 1 + (k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ ((m:ℝ)+1) * A by positivity),
    mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ m * (1+c) by positivity),
    show 0 ≤ (c+2) * ((r:ℝ)+1+k) by positivity]

/-- Mesh versions of (L.5) and (L.6). The positivity and the common
threshold for all observed sets hold at fixed physical volume. -/
theorem tfim_mesh_estimates (K g : ℝ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
    ∀ Y : SpinCutMatrix (Site L), Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
      let s := (2 * (m:ℝ))⁻¹
      let R := (Y^2)^s
      let Q := hamiltonian L b K g
      let q := gaussianParentForm Q (pauliProposals L) Y
      ∃ U : Site L → ℕ → SpinCutMatrix (Site L),
        (∀ i r, ∃ V, U i r * exp (s • Q) = spinEmbedExterior (rodBoxInterior b i r) V) ∧
        ∀ᶠ N : ℕ in atTop, ∀ B : Finset (Site L),
          let J := tfimMeshMark b K g s B N
          signedMeshVariation m R J ≤ Real.exp (C * (B.card + 1)) ∧
          ∀ (i : Site L) (r : ℕ) (f : (Fin m → MeshRecord B N) → SpinCutMatrix (Site L)),
            (∀ w y x, ‖f w y x‖ ≤ 1) →
            ‖gaussianVectorizeEquiv _ (signedMeshTest R J f - signedMeshTest (U i r) J f)‖ ≤
              Real.exp (C * ((r:ℝ) + 1 + B.card)) * q^s := by
  obtain ⟨m₀,h₀⟩ := tfim_boxErasure K g
  obtain ⟨n,hn⟩ := exists_nat_gt (10 * max |K| |g|)
  refine ⟨max n m₀, fun m hm' hm => ?_⟩
  obtain ⟨A,hA,hbox⟩ := h₀ m (le_trans (le_max_right _ _) hm') hm
  let s := (2 * (m:ℝ))⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hhalf : s ≤ 1/2 := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [show s = 1 / (2 * (m:ℝ)) from (one_div _).symm]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsmall : 10 * max |K| |g| * |s| ≤ 1/2 := by
    have hnm : (n:ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_left _ _) hm' : n ≤ m)
    rw [abs_of_pos hs]
    unfold s
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  let c := 1 + 4 * |g| * s
  have hc : 0 < c := by unfold c; positivity
  let C := ((m:ℝ)+1) * (A + c + 2)
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro L b hb Y hy hY _ R Q q
  have hx : schattenEven m R = 1 := (schattenEven_unit_root hy hY hm).2
  have hq : 0 ≤ q := gaussianParentForm_nonneg _ _ _
  have hU (i : Site L) (r : ℕ) : ∃ U : SpinCutMatrix (Site L),
      (∃ V, U * exp (s • Q) = spinEmbedExterior (rodBoxInterior b i r) V) ∧
      schattenEven m (R - U) ≤ Real.exp (A * (r+1)) * q^s ∧
      schattenEven m U ≤ Real.exp (A * (r+1)) := by
    obtain ⟨U,_,V,_,hv,hd,hu⟩ := hbox L b hb Y hy hY i r
    exact ⟨U,⟨V,hv⟩,hd,hu⟩
  choose U hu using hU
  refine ⟨U,fun i r => (hu i r).1,?_⟩
  filter_upwards [tfim_meshMark_bound (L := L) b hs hhalf hsmall] with N hbnd
  intro B J
  have hj : (∑ w, ‖J w‖) ≤ 2 * Real.exp (c * B.card) := hbnd B
  constructor
  · have h := signedMeshVariation_crude hm R J hx.le
    rw [one_pow, one_mul] at h
    refine h.trans ((mesh_mark_pow hc.le (by positivity) hj m).trans (Real.exp_le_exp.mpr ?_))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold C
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  · intro i r f hf
    have hr : schattenEven m R ≤ Real.exp (A * (r+1)) :=
      hx.le.trans (Real.one_le_exp (by positivity))
    exact (signedMeshTest_difference hm R (U i r) J f hf hr (hu i r).2.2 (hu i r).2.1).trans
      (mesh_replace_budget hA.le hc.le (by positivity) (by positivity) hj m r)

theorem signedMeshVariation_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Finset ι} (hb : B.Nonempty) {N m : ℕ} {X : SpinCutMatrix ι}
    {J : MeshRecord B N → SpinCutMatrix ι} {C : ℝ} (hc : 0 ≤ C)
    (h : signedMeshVariation m X J ≤ Real.exp (C * (B.card + 1))) :
    signedMeshVariation m X J ≤ Real.exp (2 * C * B.card) := by
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hB : (1:ℝ) ≤ B.card := by exact_mod_cast hb.card_pos
  nlinarith

end TFIMCKG
