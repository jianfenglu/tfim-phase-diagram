module

public import TFIMCKG.NewResults.Paths.Return
public import TFIMCKG.NewResults.Paths.Replace

/-! Interior replacement and terminal flip error with the actual Gaussian
root on every sufficiently fine mesh. Only the conditional ratio and
the small variation exponent need further estimates here. -/

@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace Filter
open scoped Matrix MatrixOrder ComplexOrder ContinuousFunctionalCalculus

variable {L m N : ℕ}

theorem rodBoxRing_disjoint (b : Boundary) (i : Site L) (r : ℕ) :
    Disjoint (rodBoxRing b i r) (rodBoxInterior b i r) := by
  simp only [Finset.disjoint_left, mem_rodBoxRing, mem_rodBoxInterior]
  exact fun x h => not_lt.mpr h.ge

theorem rodBoxInterior_self (b : Boundary) (i : Site L) {r : ℕ} (hr : 0 < r) :
    i ∈ rodBoxInterior b i r := by
  cases b <;> simpa [rodBoxDistance, disorderedCoordinateDistance] using hr

private theorem mesh_pair_budget {C e : ℝ} (hc : 0 < C) (he : 0 ≤ e) (r a d : ℕ) :
    Real.exp (C * (r+1+a)) * e + Real.exp (C * (r+1+d)) * e ≤
      Real.exp ((C+1) * (r+1+a+d)) * e := by
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ he
  let t := (r:ℝ)+1+a+d
  have ht : 1 ≤ t := by
    unfold t
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) d]
  have h₂ : (2:ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  calc
    _ ≤ Real.exp (C*t) + Real.exp (C*t) := by
      apply add_le_add <;> apply Real.exp_le_exp.mpr <;>
        apply mul_le_mul_of_nonneg_left _ hc.le <;> unfold t <;>
        linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) d]
    _ = 2 * Real.exp (C*t) := by ring
    _ ≤ Real.exp t * Real.exp (C*t) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by rw [← Real.exp_add]; unfold t; congr 1; ring

/-- The three bounds use one constant, before the volume is chosen.
Endpoint ratios may be estimated by any positive c and e. -/
def MeshPathBounds (b : Boundary) (K g : ℝ) (m : ℕ) (C : ℝ)
    (Y : SpinCutMatrix (Site L)) (N : ℕ) : Prop :=
  let s := (2 * (m:ℝ))⁻¹
  let R := (Y^2)^s
  let E := exp (s • hamiltonian L b K g)
  let T := meshSlice L b K g (s/N)
  let Z := (R * (E * T^N))^m
  let J := fun B => tfimMeshMark b K g s B N
  let q := gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y
  (∀ B, signedMeshVariation m R (J B) ≤ Real.exp (C * (B.card+1))) ∧
  ∀ (i : Site L) (r : ℕ),
    let S := rodBoxInterior b i r
    let B := rodBoxRing b i r
    (∀ D : Finset (Site L), Disjoint D S → (∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ D) →
      ∀ (A : Finset (Site L)) (hA : A ⊆ S)
      (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L)), (∀ w y x, ‖f w y x‖ ≤ 1) →
      ‖gaussianVectorizeEquiv _ (signedMeshTest R (J A) f -
        signedMeshTest R (J D) (meshConditional b K g (s/N) hA f))‖ ≤
        Real.exp (C * ((r:ℝ)+1+A.card+D.card)) * q^s) ∧
    (0 < r → ∀ (c e : ℝ), 0 < c → 0 < e → ∀ F : SpinCutMatrix (Site L),
      let f := meshConditionalFlip b K g (s/N) (m := m) (N := N) (B := B) S i
      (∀ w y x, ‖f w y x‖ ≤ c) → (∀ w y x, ‖f w y x - F y x‖ ≤ e) →
      ‖gaussianVectorizeEquiv _ (pauliX i * Z - F ⊙ Z)‖ ≤
        (1+c) * (Real.exp (C * ((r:ℝ)+1+B.card)) * q^s) +
          e * signedMeshVariation m R (J B))

theorem tfim_meshPathBounds (K : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
    ∀ Y : SpinCutMatrix (Site L), Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
      ∀ᶠ N : ℕ in atTop, MeshPathBounds b K g m C Y N := by
  obtain ⟨m₀,h₀⟩ := tfim_mesh_estimates K g
  refine ⟨m₀,fun m hle hm => ?_⟩
  obtain ⟨C,hc,H⟩ := h₀ m hle hm
  refine ⟨C+1, by positivity, ?_⟩
  intro L b hb Y hy hn
  obtain ⟨U,hU,hest⟩ := H L b hb Y hy hn
  filter_upwards [hest, eventually_gt_atTop 0] with N he hN
  unfold MeshPathBounds
  intro s R E T Z J q
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < s / (N:ℝ) := by positivity
  have hq : 0 ≤ q := gaussianParentForm_nonneg _ _ _
  have hC : C ≤ C + 1 := by linarith
  refine ⟨fun B => (he B).1.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hC (by positivity))),?_⟩
  intro i r S B
  have hsB : ∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ B := rodBoxInterior_touchedBonds_subset b i r
  have hd : Disjoint B S := rodBoxRing_disjoint b i r
  obtain ⟨V,hv⟩ := hU i r
  constructor
  · intro D hdD hsD A hA f hf
    exact (signedMeshTest_return b K g (s/N) hg ht hm hN hA hdD hsD R (U i r) E V hv
      ((he A).2 i r) ((he D).2 i r) f hf).trans
        (mesh_pair_budget hc (Real.rpow_nonneg hq _) r A.card D.card)
  · intro hr c e hcp hep F f hf hF
    have hflip : pauliX i * ((U i r * ∑ a, J B a)^m) = signedMeshTest (U i r) (J B) f := by
      simp only [J, tfimMeshMark, meshMark_sum]
      exact signedMeshTest_flip b K g (s/N) hg ht hm hN hd hsB (U i r) E V hv
        (rodBoxInterior_self b i hr)
    have H := signedMeshTest_flip_error i R (U i r) (J B) F f ((he B).2 i r) hcp hf hep hF hflip
    simp only [J, tfimMeshMark, meshMark_sum] at H
    refine H.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (by positivity))) (by positivity)

end TFIMCKG
