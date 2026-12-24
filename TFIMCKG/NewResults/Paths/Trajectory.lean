module

public import TFIMCKG.NewResults.Paths.Record
import Mathlib.Data.Matrix.Basis

/-! Exact path expansion of the observed finite transfer, L5897–5899.
Index zero is the final slice and the last index is the initial slice.
The path may have zero steps. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix

variable {ι : Type*} {N : ℕ}

abbrev MeshTrajectory (ι : Type*) (N : ℕ) := Fin (N+1) → SpinConfig ι

/-- Observation in the order used in the operator product. -/
def meshRead (B : Finset ι) (z : MeshTrajectory ι N) : MeshRecord B N :=
  (fun i => z (Fin.last N) i, fun j => meshDiff B (z j.castSucc) (z j.succ))

theorem meshRead_cons (B : Finset ι) (u : SpinConfig ι) (z : MeshTrajectory ι N) :
    meshRead B (N := N+1) (Fin.cons u z) =
      ((meshRead B z).1, Fin.cons (meshDiff B u (z 0)) (meshRead B z).2) := by
  apply Prod.ext
  · simp [meshRead, ← Fin.succ_last]
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [meshRead]
    · simp [meshRead]

variable [Fintype ι]

def meshPathUnit (T : SpinCutMatrix ι) (z : MeshTrajectory ι N) : SpinCutMatrix ι :=
  Matrix.single (z 0) (z (Fin.last N)) (∏ j : Fin N, T (z j.castSucc) (z j.succ))

theorem meshPathUnit_cons (T : SpinCutMatrix ι) (u : SpinConfig ι) (z : MeshTrajectory ι N) :
    meshPathUnit T (N := N+1) (Fin.cons u z) =
      Matrix.single u (z (Fin.last N)) (T u (z 0) * ∏ j : Fin N, T (z j.castSucc) (z j.succ)) := by
  rw [meshPathUnit, Fin.prod_univ_succ]
  simp [← Fin.succ_last]

variable [DecidableEq ι]

private theorem mesh_single_column (T : SpinCutMatrix ι) (u v : SpinConfig ι) (c : ℂ) :
    T * Matrix.single u v c = ∑ x, Matrix.single x v (T x u * c) := by
  ext y x
  by_cases h : x = v
  · subst x
    simp [Matrix.mul_single_apply_same, Matrix.sum_apply, Matrix.single_apply]
  · simp [Matrix.sum_apply, h, Ne.symm h]

private theorem mesh_cons_step (B : Finset ι) (T : SpinCutMatrix ι)
    (a : SpinConfig B) (z : MeshTrajectory ι N) :
    meshMask B a T * meshPathUnit T z =
      ∑ u : SpinConfig ι, if meshDiff B u (z 0) = a then
        meshPathUnit T (N := N+1) (Fin.cons u z) else 0 := by
  rw [meshPathUnit, mesh_single_column]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : meshDiff B u (z 0) = a <;> simp [meshPathUnit_cons,h]

private theorem mesh_zero_expansion (B : Finset ι) (T : SpinCutMatrix ι)
    (a : SpinConfig B) (v : Fin 0 → SpinConfig B) :
    meshKernel B T (a,v) = ∑ z : MeshTrajectory ι 0,
      if meshRead B z = (a,v) then meshPathUnit T z else 0 := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (SpinConfig ι)).symm]
  change _ = ∑ u : SpinConfig ι, if meshRead B (N := 0) (fun _ => u) = (a,v)
    then meshPathUnit T (N := 0) (fun _ => u) else 0
  simp only [meshKernel, List.ofFn_zero, List.prod_nil, one_mul, meshRead, Prod.mk.injEq,
    Subsingleton.elim (α := Fin 0 → SpinConfig B) _ v, and_true, meshPathUnit,
    Finset.univ_eq_empty, Finset.prod_empty]
  ext y x
  simp only [meshInitial, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single_apply,
    Matrix.ite_apply, Matrix.zero_apply]
  by_cases h : y = x
  · subst x
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single y]
    · simp
      rfl
    · intro z _ hz
      simp [hz]
    · simp
  · have hn (c : SpinConfig ι) : ¬(c = y ∧ c = x) := fun hc => h (hc.1.symm.trans hc.2)
    simp [h, hn]

/-- The absolute path sum behind the relative change marks. -/
theorem meshKernel_trajectories (B : Finset ι) (T : SpinCutMatrix ι) (w : MeshRecord B N) :
    meshKernel B T w =
      ∑ z : MeshTrajectory ι N with meshRead B z = w, meshPathUnit T z := by
  simp only [Finset.sum_filter]
  induction N with
  | zero => exact mesh_zero_expansion B T w.1 w.2
  | succ N ih =>
    rcases w with ⟨x,v⟩
    rw [← Fin.cons_self_tail v]
    have hcons : meshKernel B T (N := N+1) (x, Fin.cons (v 0) (Fin.tail v)) =
        meshMask B (v 0) T * meshKernel B T (x, Fin.tail v) := by
      simp [meshKernel, List.ofFn_succ, mul_assoc, Fin.tail]
    rw [hcons, ih, Finset.mul_sum]
    let e : SpinConfig ι × MeshTrajectory ι N ≃ MeshTrajectory ι (N+1) :=
      Fin.consEquiv (fun _ => SpinConfig ι)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    have he (y : SpinConfig ι) : e (y,z) = Fin.cons y z := rfl
    simp only [he, meshRead_cons, Prod.mk.injEq, Fin.cons_inj]
    by_cases h : meshRead B z = (x, Fin.tail v)
    · rw [ite_eq_left h, mesh_cons_step]
      simp [show (meshRead B z).1 = x from congrArg Prod.fst h,
        show (meshRead B z).2 = Fin.tail v from congrArg Prod.snd h]
    · rw [ite_eq_right h, mul_zero]
      symm
      refine Finset.sum_eq_zero fun y _ => ite_eq_right ?_
      exact fun hc => h (Prod.ext hc.1 hc.2.2)

/-- Pass to full trajectories before resolving the endpoint entry.
The inserted matrix W can be arbitrary. -/
theorem signedMeshTest_trajectories (B : Finset ι) (X E W T : SpinCutMatrix ι)
    (he : X * E = W) {m : ℕ} (f : (Fin m → MeshRecord B N) → SpinCutMatrix ι) :
    signedMeshTest X (meshMark B E T) f =
      signedMeshTest W (meshPathUnit T) (fun z => f (meshRead B ∘ z)) := by
  rw [signedMeshTest_refine]
  simp only [← meshKernel_trajectories, signedMeshTest, signedSegmentProduct, List.map_ofFn,
    Function.comp_def, meshMark, ← mul_assoc, he]

end TFIMCKG
