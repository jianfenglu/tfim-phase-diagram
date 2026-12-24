module

public import TFIMCKG.NewResults.Slab.Graph
public import TFIMCKG.NewResults.Slab.Chronology
public import TFIMCKG.NewResults.Queries.Transport

/-!
# Reassembling interior rods into the open Ising mesh

In the interior both neighbors of a seam must supply the same spin.
On the exterior the spatial interaction at each step reads only its
incoming spin. No other exterior value is used as a temporal neighbor.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L m N : ℕ} {S B : Finset (Site L)} {P : Finset ↥S}
  {z : MeshQuery S B m N} {x : ↥S → MeshRod m N} {g h : ℝ}

/-- Legal interior arrays have all requested pins and all seam and
endpoint equalities. -/
def SlabLegal (P : Finset ↥S) (z : MeshQuery S B m N) (x : ↥S → MeshRod m N) : Prop :=
  (∀ i ∈ P, x i = z.2.2 i) ∧ ∀ i, rodAdmissible (z.1.1 i.val) (z.1.2 i.val) (x i)

theorem meshPinnedWeight_pos_iff (b : Boundary) (K : ℝ) (hg : 0 < g) (hh : 0 < h)
    (P : Finset ↥S) (z : MeshQuery S B m N) (x : ↥S → MeshRod m N) :
    0 < meshPinnedWeight b K g h P z x ↔ SlabLegal P z x := by
  unfold meshPinnedWeight SlabLegal
  split
  next h => exact (meshQueryWeight_pos_iff b K _ _ hg hh S B _).trans (and_iff_right h).symm
  next h => simp only [lt_self_iff_false, h, false_and]

def slabWrite (z : MeshQuery S B m N) (x : ↥S → MeshRod m N) :
    SpinConfig (FKTrotterVertex L (m*N)) :=
  fun a => slabUnroll (z.1.1 a.1) (meshRodAt S B z.2.1 x a.1) a.2

theorem slabWrite_inside (z : MeshQuery S B m N) (x : ↥S → MeshRod m N)
    (i : ↥S) (k : Fin (m*N+1)) :
    slabWrite z x (i.val,k) = slabUnroll (z.1.1 i.val) (x i) k := by
  simp only [slabWrite, meshRodAt, dite_eq_left i.property]

theorem slabWrite_outside (z : MeshQuery S B m N) (x y : ↥S → MeshRod m N)
    {i : Site L} (hi : i ∉ S) (k : Fin (m*N+1)) :
    slabWrite z x (i,k) = slabWrite z y (i,k) := by
  simp only [slabWrite, meshRodAt, dite_eq_right hi]

theorem slabWrite_succ (z : MeshQuery S B m N) (x : ↥S → MeshRod m N)
    (i : Site L) (j : Fin m) (k : Fin N) :
    slabWrite z x (i,(finProdFinEquiv (j,k)).succ) =
      meshRodAt S B z.2.1 x i j k.succ :=
  slabUnroll_succ _ _ _ _

theorem slabWrite_castSucc (hm : 0 < m) (hN : 0 < N) (hx : SlabLegal P z x)
    (i : ↥S) (j : Fin m) (k : Fin N) :
    slabWrite z x (i.val,(finProdFinEquiv (j,k)).castSucc) = x i j k.castSucc := by
  rw [slabWrite_inside, ← slabTimeIndex_castSucc]
  exact congrFun (congrFun (slabRod_slabUnroll hm hN (hx.2 i)) j) _

theorem slabWrite_action (b : Boundary) (K h : ℝ) (z : MeshQuery S B m N)
    (x : ↥S → MeshRod m N) :
    (∑ e ∈ disorderedTouchedBonds b S, ∑ k : Fin (m*N),
      h*K * ∏ i ∈ e, spin (slabWrite z x (i,k.succ))) =
    meshRodAction b S K h (meshRodAt S B z.2.1 x) := by
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [slabWrite_succ]

theorem meshRodTime_slabWrite (hg : 0 < g) (hh : 0 < h)
    (hm : 0 < m) (hN : 0 < N) (hx : SlabLegal P z x) (i : ↥S) :
    meshRodTime g h (z.1.1 i.val) (z.1.2 i.val) (x i) =
      trotterTemporalPrefactor (h*g) ^ (m*N) *
        ∏ k : Fin (m*N), Real.exp (trotterTemporalIsing (h*g) *
          spin (slabWrite z x (i.val,k.castSucc)) * spin (slabWrite z x (i.val,k.succ))) := by
  rw [meshRodTime, ite_eq_left (hx.2 i), ← Equiv.prod_comp finProdFinEquiv,
    Fintype.prod_prod_type]
  simp only [slabWrite_castSucc hm hN hx, slabWrite_succ, meshRodAt, dite_eq_left i.property]
  simp only [transverseKernelFactor_eq_ising (h*g) (mul_pos hh hg), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm N]

/-- The prefactor is common to every legal interior sample and is
independent of all exterior profiles. -/
theorem meshPinnedWeight_slabWrite (b : Boundary) (K : ℝ) (hg : 0 < g) (hh : 0 < h)
    (hm : 0 < m) (hN : 0 < N) (hx : SlabLegal P z x) :
    meshPinnedWeight b K g h P z x =
      (trotterTemporalPrefactor (h*g) ^ (m*N)) ^ S.card *
        slabWeight b S (m*N) K g h (slabWrite z x) := by
  rw [meshPinnedWeight, ite_eq_left hx.1, meshQueryWeight_product, slabWeight_eq, slabWrite_action]
  dsimp only
  simp only [meshRodTime_slabWrite hg hh hm hN hx, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  ring

end TFIMCKG
