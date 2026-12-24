module

public import TFIMCKG.NewResults.Queries.Spatial

/-!
# Chronological indices for the open interior mesh

Appendix L.3, p. 162, L5908–L5910. Adjacent interior fragments share the
spin at their seam. A single path of length `m * N` records that spin once.
The exterior fragments remain unconstrained.
-/

@[expose] public section
namespace TFIMCKG

variable {m N : ℕ}

/-- Time of vertex `k` in fragment `j`, including both ends of each fragment. -/
def slabTimeIndex (j : Fin m) (k : Fin (N + 1)) : Fin (m * N + 1) :=
  ⟨j.val * N + k.val, Nat.lt_succ_of_le (calc
    j.val * N + k.val ≤ j.val * N + N := Nat.add_le_add_left (Nat.le_of_lt_succ k.isLt) _
    _ = (j.val + 1) * N := (Nat.succ_mul _ _).symm
    _ ≤ m * N := Nat.mul_le_mul_right _ j.isLt)⟩

theorem slabTimeIndex_castSucc (j : Fin m) (k : Fin N) :
    slabTimeIndex j k.castSucc = (finProdFinEquiv (j, k)).castSucc := by
  apply Fin.ext
  change j.val * N + k.val = k.val + N * j.val
  rw [Nat.mul_comm, Nat.add_comm]

theorem slabTimeIndex_succ (j : Fin m) (k : Fin N) :
    slabTimeIndex j k.succ = (finProdFinEquiv (j, k)).succ :=
  Fin.ext (congrArg Nat.succ (congrArg Fin.val (slabTimeIndex_castSucc j k)))

private theorem slabTimeIndex_first (hm : 0 < m) (hN : 0 < N) :
    slabTimeIndex ⟨0, hm⟩ (⟨0, hN⟩ : Fin N).castSucc = 0 :=
  Fin.ext (Nat.zero_mul N)

private theorem slabTimeIndex_seam (j : Fin m) :
    slabTimeIndex j.succ (0 : Fin (N + 1)) = slabTimeIndex j.castSucc (Fin.last N) :=
  Fin.ext (Nat.succ_mul j.val N)

private theorem slabTimeIndex_last (m N : ℕ) :
    slabTimeIndex (Fin.last m) (Fin.last N) = Fin.last ((m + 1) * N) :=
  Fin.ext (Nat.succ_mul m N).symm

/-- Cut a single open path into fragments, retaining both copies of each seam. -/
def slabRod (m N : ℕ) (f : Fin (m * N + 1) → Bool) : MeshRod m N :=
  fun j k => f (slabTimeIndex j k)

/-- Read the initial spin and then the final vertex of each step in order. -/
def slabUnroll (y : Bool) (u : MeshRod m N) : Fin (m * N + 1) → Bool :=
  Fin.cons y fun a => u (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2.succ

theorem slabUnroll_succ (y : Bool) (u : MeshRod m N) (j : Fin m) (k : Fin N) :
    slabUnroll y u (finProdFinEquiv (j, k)).succ = u j k.succ := by
  rw [slabUnroll, Fin.cons_succ, Equiv.symm_apply_apply]

theorem slabUnroll_slabRod (m N : ℕ) (f : Fin (m * N + 1) → Bool) :
    slabUnroll (f 0) (slabRod m N f) = f := by
  funext t
  refine Fin.cases ?_ (fun a => ?_) t
  · exact Fin.cons_zero _ _
  · simp only [slabUnroll, Fin.cons_succ, slabRod, slabTimeIndex_succ,
      Prod.mk.eta, Equiv.apply_symm_apply]

theorem slabRod_injective (hm : 0 < m) (hN : 0 < N) :
    Function.Injective (slabRod m N) := by
  intro f g h
  have h₀ : f 0 = g 0 := by
    rw [← slabTimeIndex_first hm hN]
    exact congrFun (congrFun h _) _
  calc
    f = slabUnroll (f 0) (slabRod m N f) := (slabUnroll_slabRod m N f).symm
    _ = slabUnroll (g 0) (slabRod m N g) := by rw [h₀, h]
    _ = g := slabUnroll_slabRod m N g

/-- The seam equalities are automatic for a cut path, leaving only the two pins. -/
theorem rodAdmissible_slabRod_iff (hm : 0 < m) (hN : 0 < N) (y x : Bool)
    (f : Fin (m * N + 1) → Bool) :
    rodAdmissible y x (slabRod m N f) ↔ f 0 = y ∧ f (Fin.last (m * N)) = x := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h₀ : slabTimeIndex (0 : Fin (p + 1)) (0 : Fin (N + 1)) = 0 :=
    slabTimeIndex_first hm hN
  simp only [rodAdmissible, slabRod, Fin.cons_last, slabTimeIndex_last]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h
    simpa only [Fin.castSucc_zero, Fin.cons_zero, h₀] using (h 0).symm
  · intro h j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.castSucc_zero, Fin.cons_zero, h₀, h]
    · rw [Fin.castSucc_succ, Fin.cons_succ, slabTimeIndex_seam]

/-- Admissibility recovers each omitted fragment start from the preceding seam. -/
theorem slabRod_slabUnroll (hm : 0 < m) (hN : 0 < N) {y x : Bool} {u : MeshRod m N}
    (hu : rodAdmissible y x u) : slabRod m N (slabUnroll y u) = u := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  funext j k
  unfold slabRod
  refine Fin.cases ?_ (fun a => ?_) k
  · refine Fin.cases ?_ (fun i => ?_) j
    · have h₀ : slabTimeIndex (0 : Fin (p + 1)) (0 : Fin (n + 1 + 1)) = 0 :=
        slabTimeIndex_first hm hN
      rw [h₀, slabUnroll, Fin.cons_zero]
      exact hu.1 0
    · rw [slabTimeIndex_seam, ← Fin.succ_last, slabTimeIndex_succ, slabUnroll_succ]
      exact hu.1 i.succ
  · rw [slabTimeIndex_succ, slabUnroll_succ]

end TFIMCKG
