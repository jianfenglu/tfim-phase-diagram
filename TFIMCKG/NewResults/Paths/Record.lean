module

public import TFIMCKG.NewResults.Paths.Mask
public import TFIMCKG.NewResults.Paths.Variation
public import TFIMCKG.SpinTensorSplit

/-! Mesh segments with observed sites B. The record contains the starting
configuration and the changes at every step in matrix multiplication order.
In particular the two endpoints are recorded, with no identification
between successive segments. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator

variable {ι : Type*} {A B : Finset ι} {N : ℕ}

abbrev MeshRecord (B : Finset ι) (N : ℕ) := SpinConfig B × (Fin N → SpinConfig B)

def meshRestrict (h : A ⊆ B) (x : SpinConfig B) : SpinConfig A :=
  fun i => x ⟨i, h i.property⟩

def meshForget (h : A ⊆ B) (w : MeshRecord B N) : MeshRecord A N :=
  (meshRestrict h w.1, meshRestrict h ∘ w.2)

variable [DecidableEq ι] [Fintype ι]

def meshInitial (B : Finset ι) (a : SpinConfig B) : SpinCutMatrix ι :=
  Matrix.diagonal fun x => if (spinRegisterSplit B x).1 = a then 1 else 0

def meshKernel (B : Finset ι) (T : SpinCutMatrix ι) (w : MeshRecord B N) : SpinCutMatrix ι :=
  (List.ofFn (fun i => meshMask B (w.2 i) T)).prod * meshInitial B w.1

theorem meshInitial_norm (B : Finset ι) (a : SpinConfig B) : ‖meshInitial B a‖ ≤ 1 := by
  rw [meshInitial, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  split <;> simp

theorem meshInitial_sum (B : Finset ι) : (∑ a, meshInitial B a) = 1 := by
  ext y x
  by_cases h : y = x
  · subst y
    simp [meshInitial, Matrix.sum_apply]
  · simp [meshInitial, Matrix.sum_apply, h]

omit [Fintype ι] in
theorem meshMask_sum (B : Finset ι) (T : SpinCutMatrix ι) : (∑ a, meshMask B a T) = T := by
  ext y x
  simp [Matrix.sum_apply]

theorem meshKernel_sum (B : Finset ι) (T : SpinCutMatrix ι) (N : ℕ) :
    (∑ w : MeshRecord B N, meshKernel B T w) = T^N := by
  have h := signedSegmentProduct_sum (m := N) (1 : SpinCutMatrix ι)
    (fun _ a => meshMask B a T)
  simp only [signedSegmentProduct, List.map_ofFn, Function.comp_def, one_mul, meshMask_sum,
    List.ofFn_const, List.map_replicate, List.prod_replicate] at h
  rw [Fintype.sum_prod_type]
  simp only [meshKernel, ← Finset.sum_mul, h, ← Finset.mul_sum, meshInitial_sum, mul_one]

omit [Fintype ι] in
theorem meshMask_forget (h : A ⊆ B) (a : SpinConfig A) (T : SpinCutMatrix ι) :
    (∑ b with meshRestrict h b = a, meshMask B b T) = meshMask A a T := by
  ext y x
  simp only [Matrix.sum_apply, meshMask_apply, Finset.sum_ite_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rfl

theorem meshInitial_forget (h : A ⊆ B) (a : SpinConfig A) :
    (∑ b with meshRestrict h b = a, meshInitial B b) = meshInitial A a := by
  ext y x
  by_cases he : y = x
  · subst y
    simp only [meshInitial, Matrix.sum_apply, Matrix.diagonal_apply_eq, Finset.sum_ite_eq,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · simp [meshInitial, Matrix.sum_apply, he]

/-- Marginalization of the finite transfer is a literal fiber sum. -/
theorem meshKernel_forget (h : A ⊆ B) (T : SpinCutMatrix ι) (v : MeshRecord A N) :
    (∑ w : MeshRecord B N with meshForget h w = v, meshKernel B T w) = meshKernel A T v := by
  rcases v with ⟨a,v⟩
  have hp := signedSegmentProduct_fiber (1 : SpinCutMatrix ι) (fun b => meshMask B b T)
    (meshRestrict h) v
  simp only [signedSegmentProduct, List.map_ofFn, Function.comp_def, one_mul,
    meshMask_forget] at hp
  have hf : Finset.univ.filter (fun w : MeshRecord B N => meshForget h w = (a,v)) =
      ({b | meshRestrict h b = a} : Finset (SpinConfig B)) ×ˢ
      ({u | meshRestrict h ∘ u = v} : Finset (Fin N → SpinConfig B)) := by
    ext w
    simp [meshForget]
  rw [hf, Finset.sum_product]
  simp only [meshKernel, ← Finset.sum_mul, Function.comp_def, hp, ← Finset.mul_sum,
    meshInitial_forget]

/-- A true, unmodified prefactor may be included before the mesh limit. -/
def meshMark (B : Finset ι) (E T : SpinCutMatrix ι) (w : MeshRecord B N) : SpinCutMatrix ι :=
  E * meshKernel B T w

theorem meshMark_sum (B : Finset ι) (E T : SpinCutMatrix ι) (N : ℕ) :
    (∑ w : MeshRecord B N, meshMark B E T w) = E * T^N := by
  simp only [meshMark, ← Finset.mul_sum, meshKernel_sum]

theorem meshMark_forget (h : A ⊆ B) (E T : SpinCutMatrix ι) (v : MeshRecord A N) :
    (∑ w : MeshRecord B N with meshForget h w = v, meshMark B E T w) = meshMark A E T v := by
  simp only [meshMark, ← Finset.mul_sum, meshKernel_forget]

theorem meshMark_test_forget (h : A ⊆ B) (X E T : SpinCutMatrix ι) {m : ℕ}
    (f : (Fin m → MeshRecord A N) → SpinCutMatrix ι) :
    signedMeshTest X (meshMark B E T) (fun w => f (meshForget h ∘ w)) =
      signedMeshTest X (meshMark A E T) f := by
  rw [signedMeshTest_refine]
  simp only [meshMark_forget]

theorem meshMark_variation_mono (h : A ⊆ B) (m N : ℕ) (X E T : SpinCutMatrix ι) :
    signedMeshVariation m X (meshMark (N := N) A E T) ≤
      signedMeshVariation m X (meshMark (N := N) B E T) := by
  simpa only [meshMark_forget] using signedMeshVariation_mono m X
    (meshMark (N := N) B E T) (meshForget h)

theorem meshMark_variation_empty (m N : ℕ) (X E T : SpinCutMatrix ι) :
    signedMeshVariation m X (meshMark (N := N) ∅ E T) =
      ‖gaussianVectorizeEquiv _ ((X * (E * T^N))^m)‖ := by
  let : IsEmpty (↑(∅ : Finset ι)) := ⟨fun i => Finset.notMem_empty _ i.property⟩
  let : Unique (MeshRecord (∅ : Finset ι) N) := Unique.mk' _
  rw [signedMeshVariation_empty, meshMark_sum]

end TFIMCKG
