module

public import TFIMCKG.NewResults.Paths.Bridge

/-! Interior replacement in the signed sum, L5908. The test depends on
both full endpoints. Division takes place only on a positive, ordinary
conditional transfer. There is no nonvanishing hypothesis on the exterior. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix

variable {L m N : ℕ} (b : Boundary) {S A B : Finset (Site L)} (K g h : ℝ)

/-- The conditional push of an arbitrary interior test to the boundary. -/
def meshConditional (hA : A ⊆ S)
    (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L))
    (w : Fin m → MeshRecord B N) : SpinCutMatrix (Site L) :=
  Matrix.of fun y x =>
    let v := meshProfile S B w
    let p := (spinRegisterSplit S y).1
    let q := (spinRegisterSplit S x).1
    (∑ u : MeshChain S m N, f (meshInteriorRead hA u) y x *
      (meshBridgeWeight b S K g h v p q u : ℂ)) / (meshBridgeMass b S K g h v p q : ℂ)

theorem meshConditional_norm (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (hA : A ⊆ S) (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L))
    (hf : ∀ w y x, ‖f w y x‖ ≤ 1)
    (w : Fin m → MeshRecord B N) (y x : SpinConfig (Site L)) :
    ‖meshConditional b K g h hA f w y x‖ ≤ 1 := by
  let v := meshProfile S B w
  let p := (spinRegisterSplit S y).1
  let q := (spinRegisterSplit S x).1
  have hp := meshBridgeMass_pos b S K g h hg hh hm hN v p q
  rw [meshConditional, Matrix.of_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, div_le_iff₀ hp, one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  have hu := meshBridgeWeight_nonneg b S K g h hg hh v p q u
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
  exact mul_le_of_le_one_left hu (hf _ _ _)

theorem meshConditional_mul (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (hA : A ⊆ S) (hsep : ∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ B)
    (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L))
    (v : MeshChain (SpinOutside S) m N) (y x : SpinConfig (Site L)) :
    let p := (spinRegisterSplit S y).1
    let q := (spinRegisterSplit S x).1
    meshConditional b K g h hA f (meshExteriorRead S B v) y x *
      (meshBridgeMass b S K g h v p q : ℂ) =
        ∑ u, f (meshInteriorRead hA u) y x * (meshBridgeWeight b S K g h v p q u : ℂ) := by
  intro p q
  have hn := (meshBridgeMass_pos b S K g h hg hh hm hN v p q).ne'
  simp only [meshConditional, Matrix.of_apply, meshBridgeMass_profile b S K g h hsep,
    meshBridgeWeight_profile b S K g h hsep]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)

/-- Sum the interior coordinates first. The test on the recorded ring
can be pulled through this sum. -/
theorem signedMeshTest_exterior (hB : Disjoint B S)
    (U E : SpinCutMatrix (Site L)) (V : SpinCutMatrix (SpinOutside S))
    (hV : U * E = spinEmbedExterior S V)
    (f : (Fin m → MeshRecord B N) → SpinCutMatrix (Site L)) (y x : SpinConfig (Site L)) :
    signedMeshTest U (meshMark B E (meshSlice L b K g h)) f y x =
      ∑ v : MeshChain (SpinOutside S) m N, f (meshExteriorRead S B v) y x *
        (meshBridgeMass b S K g h v (spinRegisterSplit S y).1 (spinRegisterSplit S x).1 : ℂ) *
          meshExteriorWeight b S K g h V v (spinRegisterSplit S y).2 (spinRegisterSplit S x).2 := by
  rw [signedMeshTest_entries B U E _ _ hV, sum_meshJoin S]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [meshRead_join_exterior hB, mesh_contribution_split, meshBridgeMass,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- Exact interior transfer before taking the mesh limit. The outside
coefficient is identical on both sides and need not be cancelled. -/
theorem signedMeshTest_conditional (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (hA : A ⊆ S) (hB : Disjoint B S)
    (hsep : ∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ B)
    (U E : SpinCutMatrix (Site L)) (V : SpinCutMatrix (SpinOutside S))
    (hV : U * E = spinEmbedExterior S V)
    (f : (Fin m → MeshRecord A N) → SpinCutMatrix (Site L)) :
    signedMeshTest U (meshMark A E (meshSlice L b K g h)) f =
      signedMeshTest U (meshMark B E (meshSlice L b K g h)) (meshConditional b K g h hA f) := by
  ext y x
  rw [signedMeshTest_entries A U E _ _ hV, sum_meshJoin S,
    signedMeshTest_exterior b K g h hB U E V hV]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [meshConditional_mul b K g h hg hh hm hN hA hsep, Finset.sum_mul]
  simp only [meshRead_join_interior hA, mesh_contribution_split, mul_assoc]

/-- Ratio on the positive transfer only. Endpoint y is the terminal one. -/
def meshConditionalFlip (S : Finset (Site L)) (i : Site L)
    (w : Fin m → MeshRecord B N) : SpinCutMatrix (Site L) :=
  Matrix.of fun y x =>
    let v := meshProfile S B w
    let p := (spinRegisterSplit S y).1
    let p' := (spinRegisterSplit S (flip i y)).1
    let q := (spinRegisterSplit S x).1
    (meshBridgeMass b S K g h v p' q : ℂ) / (meshBridgeMass b S K g h v p q : ℂ)

theorem signedMeshTest_flip (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N)
    (hB : Disjoint B S) (hsep : ∀ e ∈ disorderedTouchedBonds b S, e ⊆ S ∪ B)
    (U E : SpinCutMatrix (Site L)) (V : SpinCutMatrix (SpinOutside S))
    (hV : U * E = spinEmbedExterior S V) {i : Site L} (hi : i ∈ S) :
    pauliX i * ((U * (E * meshSlice L b K g h ^ N))^m) =
      signedMeshTest U (meshMark B E (meshSlice L b K g h))
        (meshConditionalFlip b K g h (m := m) (N := N) S i) := by
  have ho (y : SpinConfig (Site L)) :
      (spinRegisterSplit S (flip i y)).2 = (spinRegisterSplit S y).2 := by
    funext j
    exact flip_apply_ne (show j.val ≠ i from fun hj => j.property (hj.symm ▸ hi)) y
  rw [← meshMark_sum B E (meshSlice L b K g h) N, ← signedMeshTest_total U]
  ext y x
  rw [pauliX_mul_apply, signedMeshTest_exterior b K g h hB U E V hV,
    signedMeshTest_exterior b K g h hB U E V hV]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hn := (meshBridgeMass_pos b S K g h hg hh hm hN v
    (spinRegisterSplit S y).1 (spinRegisterSplit S x).1).ne'
  simp only [meshConditionalFlip, Matrix.of_apply, meshBridgeMass_profile b S K g h hsep,
    ho, one_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)]

end TFIMCKG
