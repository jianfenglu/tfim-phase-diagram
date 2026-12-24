module

public import TFIMCKG.NewResults.Paths.Trajectory

/-! Resolve the complete matrix product at prescribed global endpoints.
Each seam is allowed its own mismatch of the two adjacent fragments. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix

variable {ι : Type*} {m N : ℕ}

abbrev MeshChain (ι : Type*) (m N : ℕ) := Fin m → MeshTrajectory ι N

/-- The initial endpoint of each fragment, preceded by the output row. -/
def meshEnds (y : SpinConfig ι) (z : MeshChain ι m N) : Fin (m+1) → SpinConfig ι :=
  Fin.cons y fun j => z j (Fin.last N)

theorem meshEnds_cons (y : SpinConfig ι) (q : MeshTrajectory ι N) (z : MeshChain ι m N) :
    meshEnds y (m := m+1) (Fin.cons q z) =
      Fin.cons y (meshEnds (q (Fin.last N)) z) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [meshEnds]
  · refine Fin.cases ?_ (fun k => ?_) j <;> simp [meshEnds]

variable [Fintype ι] [DecidableEq ι]

def meshSeams (W : SpinCutMatrix ι) (z : MeshChain ι m N) (y x : SpinConfig ι) : ℂ :=
  (∏ j : Fin m, W (meshEnds y z j.castSucc) (z j 0)) *
    (if meshEnds y z (Fin.last m) = x then 1 else 0)

def meshBulk (T : SpinCutMatrix ι) (z : MeshChain ι m N) : ℂ :=
  ∏ j : Fin m, ∏ k : Fin N, T (z j k.castSucc) (z j k.succ)

private theorem mesh_unit_mul (W A : SpinCutMatrix ι) (u v y x : SpinConfig ι) (c : ℂ) :
    (W * Matrix.single u v c * A) y x = W y u * c * A v x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single v]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem signedSegmentProduct_path (W T : SpinCutMatrix ι) (z : MeshChain ι m N)
    (y x : SpinConfig ι) :
    signedSegmentProduct W (List.ofFn (meshPathUnit T ∘ z)) y x =
      meshSeams W z y x * meshBulk T z := by
  induction m generalizing y with
  | zero =>
    simp [signedSegmentProduct, meshSeams, meshEnds, meshBulk, Matrix.one_apply]
  | succ m ih =>
    rw [← Fin.cons_self_tail z]
    let q := z 0
    let v := Fin.tail z
    have hh : signedSegmentProduct W (List.ofFn (meshPathUnit T ∘ Fin.cons q v)) =
        W * meshPathUnit T q * signedSegmentProduct W (List.ofFn (meshPathUnit T ∘ v)) := by
      simp [signedSegmentProduct, List.ofFn_succ, Function.comp_def]
    rw [hh, meshPathUnit, mesh_unit_mul, ih]
    simp only [meshSeams, meshBulk, meshEnds_cons, Fin.prod_univ_succ, Fin.castSucc_zero,
      Fin.cons_zero, ← Fin.succ_last, ← Fin.succ_castSucc, Fin.cons_succ]
    ring

theorem signedMeshTest_entries (B : Finset ι) (X E W T : SpinCutMatrix ι)
    (he : X * E = W) (f : (Fin m → MeshRecord B N) → SpinCutMatrix ι)
    (y x : SpinConfig ι) :
    signedMeshTest X (meshMark B E T) f y x =
      ∑ z : MeshChain ι m N, f (meshRead B ∘ z) y x * (meshSeams W z y x * meshBulk T z) := by
  rw [signedMeshTest_trajectories B X E W T he, signedMeshTest, Matrix.sum_apply]
  simp only [Matrix.hadamard_apply, signedSegmentProduct_path]

omit [DecidableEq ι] in
theorem meshSeams_one (z : MeshChain ι m N) (y x : SpinConfig ι) :
    meshSeams 1 z y x = if (∀ j, meshEnds y z j.castSucc = z j 0) ∧
        meshEnds y z (Fin.last m) = x then 1 else 0 := by
  unfold meshSeams
  simp only [Matrix.one_apply]
  by_cases h : ∀ j, meshEnds y z j.castSucc = z j 0
  · simp [h]
  · have he := not_forall.mp h
    obtain ⟨j,hj⟩ := he
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    simp [h]

omit [DecidableEq ι] in
theorem meshSeams_one_attained (hm : 0 < m) (hN : 0 < N) (y x : SpinConfig ι) :
    ∃ z : MeshChain ι m N, meshSeams 1 z y x = 1 := by
  let z : MeshChain ι m N := fun j t => if j.val+1 = m ∧ t.val = N then x else y
  refine ⟨z,?_⟩
  rw [meshSeams_one]
  refine ite_eq_left ⟨?_,?_⟩
  · intro j
    have he : meshEnds y z j.castSucc = y := by
      cases m with
      | zero => omega
      | succ m =>
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [meshEnds]
        · have h : i.val ≠ m := by omega
          simp [meshEnds, z, h]
    rw [he]
    simp [z, hN.ne]
  · cases m with
    | zero => omega
    | succ m => simp [meshEnds, ← Fin.succ_last, z]

end TFIMCKG
