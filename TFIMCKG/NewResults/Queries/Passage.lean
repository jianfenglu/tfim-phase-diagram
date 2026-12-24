module

public import TFIMCKG.NewResults.Queries.Shrink
public import TFIMCKG.NewResults.Paths.Limits
public import TFIMCKG.NewResults.Assembly.Terminal

/-!
# Passing from the finite positive estimates to the terminal flip bound

Only a fixed finite number of concentric rings is used. It is enough to
establish the two positive estimates simultaneously on arbitrarily fine
meshes of each fixed box. No convergence in the volume is used.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace Filter
open scoped Matrix MatrixOrder ComplexOrder ContinuousFunctionalCalculus

variable {L m N r t : ℕ} {b : Boundary} {K g c C H δ : ℝ}

/-- Full dependence on the fragmented boundary and both endpoint arrays
is permitted in the conditional flip ratio. Its comparator is the unmarked
discrete transfer on the same mesh. -/
def MeshRatioControl (b : Boundary) (K g : ℝ) (m N : ℕ) (c H : ℝ)
    (i : Site L) (r : ℕ) : Prop :=
  let h := (2 * (m : ℝ))⁻¹ / N
  let U := (meshSlice L b K g h ^ N)^m
  let f := meshConditionalFlip b K g h (m := m) (N := N) (B := rodBoxRing b i r)
    (rodBoxInterior b i r) i
  (∀ w y x, ‖f w y x‖ ≤ H) ∧
    (∀ w y x, ‖f w y x - U (flip i y) x / U y x‖ ≤ H * Real.exp (-c*r))

/-- Joint positive-measure estimates from Appendix L.2.5. Constants are
chosen before any spatial graph or endpoints. The mesh may depend on the
finite spatial data. -/
def MeshPositiveEstimates (K g : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ (t : ℕ) (δ c H : ℝ) (r₁ : ℕ), 1 ≤ t ∧
    0 < δ ∧ δ ≤ 1 / (16 * (queryDegree t : ℝ)) ∧ 0 < c ∧ 0 < H ∧
    ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
    ∀ r : ℕ, r₁ ≤ r → 6*r < L → ∀ i : Site L,
    ∃ᶠ N : ℕ in atTop,
      (∀ j, r ≤ j → j ≤ 2*r → MeshShellControl b K g m N t δ i j) ∧
        MeshRatioControl b K g m N c H i r

private theorem mesh_final_budget {q V u : ℝ} {k : ℕ}
    (hc : 0 < c) (hH : 0 < H) (hr : (1 : ℝ) ≤ r) (hq : 0 ≤ q)
    (hu : u ≤ 35*C*r)
    (hv : V ≤ Real.exp (C+c/2*r) + k*(Real.exp (35*C*r)*q)) :
    (1+H) * (Real.exp u*q) + (H * Real.exp (-c*r)) * V ≤
      H * Real.exp C * Real.exp (-(c/2)*r) +
        Real.exp ((35*C + (H + H*k))*r) * q := by
  let Z := Real.exp (35*C*r) * q
  let d := H * Real.exp (-c*r)
  have hd : 0 ≤ d := by unfold d; positivity
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hdH : d ≤ H := mul_le_of_le_one_right hH.le
    (Real.exp_le_one_iff.mpr (by have := Nat.cast_nonneg (α := ℝ) r; nlinarith))
  have hbd : d * Real.exp (C+c/2*r) = H * Real.exp C * Real.exp (-(c/2)*r) := by
    unfold d
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hcost : 1+H+H*k ≤ Real.exp ((H+H*k)*r) := by
    have h := le_mul_of_one_le_right (by positivity : 0 ≤ H+H*k) hr
    linarith only [h, Real.add_one_le_exp ((H+H*k)*r)]
  calc
    _ ≤ (1+H)*Z + d*(Real.exp (C+c/2*r) + k*Z) := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (mul_le_mul_of_nonneg_left hv hd)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) hq
    _ = d * Real.exp (C+c/2*r) + (1+H+d*k)*Z := by ring
    _ ≤ d * Real.exp (C+c/2*r) + Real.exp ((H+H*k)*r)*Z := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        ((add_le_add_right (mul_le_mul_of_nonneg_right hdH (Nat.cast_nonneg _)) _).trans hcost)
        hz) _
    _ = _ := by
      rw [hbd, add_mul (35*C), Real.exp_add, mul_left_comm (Real.exp ((H+H*k)*r))]
      simp only [mul_assoc]

private theorem mesh_terminal_finite {Y : SpinCutMatrix (Site L)} {i : Site L} {k : ℕ}
    (hp : MeshPathBounds b K g m C Y N) (hratio : MeshRatioControl b K g m N c H i r)
    (hC : 0 < C) (hc : 0 < c) (hH : 0 < H) (hr : 0 < r)
    (hv : let q := gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y
          meshRingVariation b K g m N Y i r ≤ Real.exp (C+c/2*r) +
            k * (Real.exp (35*C*r) * q^((2 * (m:ℝ))⁻¹))) :
    let s := (2 * (m:ℝ))⁻¹
    let R := (Y^2)^s
    let E := exp (s • hamiltonian L b K g)
    let T := meshSlice L b K g (s/N)
    let Z := (R * (E * T^N))^m
    let U := (T^N)^m
    let F := Matrix.of fun y x => U (flip i y) x / U y x
    let q := gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y
    ‖gaussianVectorizeEquiv _ (pauliX i * Z - F ⊙ Z)‖ ≤
      H * Real.exp C * Real.exp (-(c/2)*r) +
        Real.exp ((35*C + (H + H*k))*r) * q^s := by
  intro s R E T Z U F q
  have hq : 0 ≤ q := gaussianParentForm_nonneg _ _ _
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have he := (hp.2 i r).2 hr H (H * Real.exp (-c*r)) hH (by positivity) F hratio.1 hratio.2
  refine he.trans (mesh_final_budget hc hH hr' (Real.rpow_nonneg hq s) ?_ hv)
  rw [mul_comm 35, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [card_rodBoxRing_window b i hr le_rfl (by omega), hr']

/-- Positive transfer estimates suffice for (L.12) with all constants before
the volume, with no uniform convergence requirement on different volumes. -/
theorem tfim_terminalFlipEstimate_of_inputs (hg : 0 < g) (hpos : MeshPositiveEstimates K g) :
    TFIMTerminalFlipEstimate K g := by
  obtain ⟨m₀,h₀⟩ := tfim_meshPathBounds K hg
  refine ⟨m₀,?_⟩
  intro m hle hm
  obtain ⟨C,hC,hpath⟩ := h₀ m hle hm
  obtain ⟨t,δ,c,H,r₁,ht,hδ,hsmall,hc,hH,hmesh⟩ := hpos m hm
  obtain ⟨k,r₂,hk⟩ := meshRing_estimate_of_inputs hC ht (show 0 < c/2 by positivity)
  refine ⟨c/2,H*Real.exp C,35*C+(H+H*k),max 1 (max r₁ r₂),
    by positivity, by positivity, by positivity, ?_⟩
  intro L b hb Y hY hn r hr hL i
  have hr' : 0 < r := by omega
  have hp := hpath L b hb Y hY hn
  have hf := hmesh L b hb r (by omega) hL i
  refine le_of_tendsto_of_frequently (meshMark_terminal_flip_tendsto L b K hg hm hY hn i) ?_
  refine (hf.and_eventually (hp.and (eventually_gt_atTop 0))).mono ?_
  rintro N ⟨⟨hshell,hratio⟩,hpN,hN⟩
  have hv := hk hg hm hN hr' (by omega) hδ hsmall hpN hshell
  exact mesh_terminal_finite hpN hratio hC hc hH hr' hv

end TFIMCKG
