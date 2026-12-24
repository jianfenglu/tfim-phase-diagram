module

public import TFIMCKG.NewResults.Queries.Readout
public import TFIMCKG.NewResults.Queries.Rounds
public import TFIMCKG.NewResults.Paths.Signed

/-!
# Decrease of the signed variation exponent

Combine the finite signed replacement with the dual query bound at the
same actual root. The energy term in (L.10) involves the original Y, even
though the path transfer has not yet reached its limit.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped Matrix MatrixOrder ComplexOrder

variable {L m N j r t w : ℕ} {b : Boundary} {K g C δ ε θ u D : ℝ}
  {Y : SpinCutMatrix (Site L)} {i : Site L}

def meshRingVariation (b : Boundary) (K g : ℝ) (m N : ℕ)
    (Y : SpinCutMatrix (Site L)) (i : Site L) (j : ℕ) : ℝ :=
  let s := (2 * (m : ℝ))⁻¹
  signedMeshVariation m ((Y^2)^s) (tfimMeshMark b K g s (rodBoxRing b i j) N)

def MeshShellControl (b : Boundary) (K g : ℝ) (m N t : ℕ) (δ : ℝ)
    (i : Site L) (j : ℕ) : Prop :=
  let S := rodBoxInterior b i j
  let B := rodBoxRing b i j
  let h := (2 * (m : ℝ))⁻¹ / N
  QueryShellControl b S B t δ (meshQueryWeight b K g h S B (m := m) (N := N))

theorem card_rodBoxRing_window (b : Boundary) (i : Site L) (hr : 0 < r)
    (hj : r ≤ j) (hle : j ≤ 2*r) :
    ((rodBoxRing b i j).card : ℝ) ≤ 16 * r := by
  have h := card_rodBoxRing_le b i (hr.trans_le hj)
  exact_mod_cast (show (rodBoxRing b i j).card ≤ 16*r by omega)

theorem MeshPathBounds.ring_crude (hp : MeshPathBounds b K g m C Y N)
    (hC : 0 < C) (i : Site L) (hr : 0 < r) (hj : r ≤ j) (hle : j ≤ 2*r) :
    meshRingVariation b K g m N Y i j ≤ Real.exp (C+16*C*r) := by
  refine (hp.1 (rodBoxRing b i j)).trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left (card_rodBoxRing_window b i hr hj hle) hC.le]

private theorem mesh_triangle_norm {V : Type*} [NormedAddCommGroup V] {x y : V}
    {a b c d : ℝ} (hx : ‖x-y‖ ≤ a) (hy : ‖y‖ ≤ b) (hbc : b ≤ c) (had : a ≤ d) :
    ‖x‖ ≤ c+d := by
  calc
    _ = ‖y+(x-y)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hy.trans hbc) (hx.trans had))

theorem MeshPathBounds.ring_step (hp : MeshPathBounds b K g m C Y N)
    (hC : 0 < C) (hg : 0 < g) (hm : 0 < m) (hN : 0 < N)
    (hr : 0 < r) (hj : r ≤ j) (hle : j+w ≤ 2*r)
    (ht : 1 ≤ t) (hδ : 0 < δ) (hsmall : δ ≤ 1 / (16 * (queryDegree t : ℝ)))
    (hshell : MeshShellControl b K g m N t δ i (j+w))
    (hw : 0 < w) (hε : 0 < ε) (hcost : ∀ k ≥ w, queryWeight (queryDegree t) t k ≤ Real.exp ε)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : θ*C ≤ queryRate (queryDegree t)) (hD : 0 ≤ D)
    (hv : meshRingVariation b K g m N Y i (j+w) ≤ Real.exp (C+u) + D) :
    let s := (2 * (m : ℝ))⁻¹
    let q := gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y
    meshRingVariation b K g m N Y i j ≤
      Real.exp (C+(1-θ)*u+16*ε*r) + D + Real.exp (35*C*r) * q^s := by
  intro s q
  let R := (Y^2)^s
  let E := exp (s • hamiltonian L b K g)
  let T := meshSlice L b K g (s/N)
  let A := rodBoxRing b i j
  let B := rodBoxRing b i (j+w)
  have hA := rodBoxRing_subset_rodBoxInterior b i j hw
  have hsep : ∀ x ∈ A, w ≤ j+w - rodBoxDistance b i x := by
    intro x hx
    rw [mem_rodBoxRing.mp hx]
    omega
  have hh : 0 < s / (N:ℝ) := by unfold s; positivity
  have hAc : (A.card : ℝ) ≤ 16*r := card_rodBoxRing_window b i hr hj (by omega)
  have hBc : (B.card : ℝ) ≤ 16*r := card_rodBoxRing_window b i hr (by omega) hle
  have hbound : C * (((j+w : ℕ) : ℝ)+1+A.card+B.card) ≤ 35*C*r := by
    have hj' : ((j+w : ℕ) : ℝ) ≤ 2*r := by exact_mod_cast hle
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    rw [mul_comm 35, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hj',hr',hAc,hBc]) hC.le
  unfold meshRingVariation
  refine signedMeshVariation_le _ _ fun f hf => ?_
  have hx := (hp.2 i (j+w)).1 B (rodBoxRing_disjoint b i _)
    (rodBoxInterior_touchedBonds_subset b i _) A hA f hf
  have hy := meshConditional_signed_control (S := rodBoxInterior b i (j+w)) (A := A)
    (u := u) (C := C) b i (j+w) K g (s/N) hg hh hm hN R E T
    ht hδ hsmall hshell hcost hθ hθ' ha hD hp.1 hv hA hsep f hf
  rw [map_sub] at hx
  refine mesh_triangle_norm hx hy ?_ ?_
  · refine add_le_add_left (Real.exp_le_exp.mpr ?_) D
    linarith only [mul_le_mul_of_nonneg_left hAc hε.le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbound)
    (Real.rpow_nonneg (gaussianParentForm_nonneg _ _ _) _)

/-- Equation (L.10) on the finite mesh, given only the indicated one-site
laws and the bounds proved for the original signed functional. The spacing,
number of steps and cost constants are chosen independently of the volume,
endpoints, observation and mesh, even when a clipped ring is empty. -/
theorem meshRing_estimate_of_inputs (hC : 0 < C) (ht : 1 ≤ t) {η : ℝ} (hη : 0 < η) :
    ∃ k r₀ : ℕ, ∀ {L m N r : ℕ} {b : Boundary} {K g δ : ℝ}
      {Y : SpinCutMatrix (Site L)} {i : Site L},
    0 < g → 0 < m → 0 < N → 0 < r → r₀ ≤ r →
    0 < δ → δ ≤ 1 / (16 * (queryDegree t : ℝ)) →
    MeshPathBounds b K g m C Y N →
    (∀ j, r ≤ j → j ≤ 2*r → MeshShellControl b K g m N t δ i j) →
    let s := (2 * (m : ℝ))⁻¹
    let q := gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y
    meshRingVariation b K g m N Y i r ≤
      Real.exp (C+η*r) + k * (Real.exp (35*C*r) * q^s) := by
  obtain ⟨θ,ε,hθ,hθ',ha,hε,k,hk⟩ :=
    query_round_parameters hC (queryRate_pos (one_le_queryDegree t)) hη
  obtain ⟨w,hw,hcost⟩ := exists_queryWeight_le_exp (one_le_queryDegree t) ht hε
  refine ⟨k,k*w,?_⟩
  intro L m N r b K g δ Y i hg hm hN hr hfit hδ hsmall hp hshell s q
  have hq : 0 ≤ q := gaussianParentForm_nonneg _ _ _
  refine hk w r hfit (meshRingVariation b K g m N Y i)
    (Real.exp (35*C*r) * q^s) (by positivity)
    (fun _ hj hle => hp.ring_crude hC i hr hj hle) ?_
  intro j hj hle u D hD hv
  exact hp.ring_step hC hg hm hN hr hj hle ht hδ hsmall (hshell _ (by omega) hle)
    hw hε hcost hθ hθ' ha hD hv

end TFIMCKG
