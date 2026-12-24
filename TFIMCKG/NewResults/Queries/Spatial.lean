module

public import TFIMCKG.NewResults.Queries.Pins

/-!
# Site and bond factors for the open mesh transfer

Appendix L.3.1, pp. 161–162, L5897–L5908. Only the interior rods are
constrained at seams. Each touched bond samples both spins at the incoming
time of the step, using the prescribed fragmented profile on the outside.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L m N : ℕ}

/-- Assemble the site array, giving priority to the interior if the two sets overlap. -/
def meshRodAt (S B : Finset (Site L)) (β : ↥B → MeshRod m N) (v : ↥S → MeshRod m N)
    (x : Site L) : MeshRod m N :=
  if hx : x ∈ S then v ⟨x, hx⟩ else if hx : x ∈ B then β ⟨x, hx⟩ else fun _ _ => false

open scoped Classical in
/-- Bare temporal weight with the endpoint and seam constraints for one interior site. -/
def meshRodTime (g h : ℝ) (y x : Bool) (u : MeshRod m N) : ℝ :=
  if rodAdmissible y x u then
    ∏ j : Fin m, ∏ k : Fin N, transverseKernelFactor (h * g) (u j k.castSucc) (u j k.succ)
  else 0

/-- Spatial action on every bond meeting the interior, including the cut bonds. -/
def meshRodAction (b : Boundary) (S : Finset (Site L)) (K h : ℝ)
    (a : Site L → MeshRod m N) : ℝ :=
  ∑ e ∈ disorderedTouchedBonds b S, ∑ j : Fin m, ∑ k : Fin N,
    h * K * ∏ i ∈ e, spin (a i j k.succ)

theorem meshRodTime_pos_iff (g h : ℝ) (hg : 0 < g) (hh : 0 < h)
    (y x : Bool) (u : MeshRod m N) :
    0 < meshRodTime g h y x u ↔ rodAdmissible y x u := by
  rw [meshRodTime]
  split
  · rename_i hu
    refine iff_of_true (Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => ?_) hu
    exact iteInduction (fun _ => Real.cosh_pos _) (fun _ => Real.sinh_pos_iff.mpr (mul_pos hh hg))
  · rename_i hu
    exact iff_of_false (lt_irrefl _) hu

theorem meshRodTime_nonneg (g h : ℝ) (hg : 0 < g) (hh : 0 < h)
    (y x : Bool) (u : MeshRod m N) :
    0 ≤ meshRodTime g h y x u := by
  by_cases hu : rodAdmissible y x u
  · exact ((meshRodTime_pos_iff g h hg hh y x u).mpr hu).le
  · rw [meshRodTime, ite_eq_right hu]

private theorem prod_meshRodTime {ι : Type*} [Fintype ι] (g h : ℝ) (y x : SpinConfig ι)
    (u : MeshChain ι m N) :
    (∏ i, meshRodTime g h (y i) (x i) (meshChainRods ι m N u i)) =
      (meshSeams 1 u y x).re * ∏ j : Fin m, ∏ k : Fin N, ∏ i,
        transverseKernelFactor (h * g) (u j k.castSucc i) (u j k.succ i) := by
  classical
  unfold meshRodTime
  simp only [Fintype.prod_ite_zero, ← meshSeams_one_eq_one_iff, meshSeams_one,
    one_ne_zero.ite_eq_left_iff]
  split
  · rw [Complex.one_re, one_mul]
    exact Finset.prod_comm_cycle.symm
  · rw [Complex.zero_re, zero_mul]

private theorem exp_meshRodAction (b : Boundary) (S : Finset (Site L)) (K h : ℝ)
    (a : Site L → MeshRod m N) :
    Real.exp (meshRodAction b S K h a) =
      ∏ j : Fin m, ∏ k : Fin N, Real.exp (h * K *
        ∑ e ∈ disorderedTouchedBonds b S, ∏ i ∈ e, spin (a i j k.succ)) := by
  simp only [meshRodAction, ← Real.exp_sum, Finset.mul_sum]
  exact congrArg Real.exp Finset.sum_comm_cycle.symm

private theorem meshProfile_rodAt (S B : Finset (Site L)) (β : ↥B → MeshRod m N)
    (v : ↥S → MeshRod m N) (j : Fin m) (t : Fin (N + 1)) (i : Site L) :
    (spinRegisterSplit S).symm ((meshChainRods S m N).symm v j t,
      meshProfile S B ((meshRecordRods B m N).symm β) j t) i = meshRodAt S B β v i j t := by
  simp only [spinRegisterSplit, Equiv.piEquivPiSubtypeProd_symm_apply, meshProfile, meshRodAt]
  by_cases hi : i ∈ S
  · rw [dite_eq_left hi, dite_eq_left hi]
    rfl
  rw [dite_eq_right hi, dite_eq_right hi]
  by_cases hb : i ∈ B
  · rw [dite_eq_left hb, dite_eq_left hb]
    exact congrFun (congrFun ((meshCode B N).symm_apply_apply (fun k l => β l j k)) t) ⟨i, hb⟩
  · rw [dite_eq_right hb, dite_eq_right hb]

/-- Exact factorization of the finite query weight, including incompatible rods
and arbitrary exterior fragments. -/
theorem meshQueryWeight_product (b : Boundary) (K g h : ℝ) (S B : Finset (Site L))
    (z : MeshQuery S B m N) :
    meshQueryWeight b K g h S B z =
      (∏ i : ↥S, meshRodTime g h (z.1.1 i.val) (z.1.2 i.val) (z.2.2 i)) *
        Real.exp (meshRodAction b S K h (meshRodAt S B z.2.1 z.2.2)) := by
  rw [meshQueryWeight, meshBridgeWeight]
  simp only [meshInteriorStep, Finset.prod_mul_distrib, meshProfile_rodAt]
  rw [← mul_assoc, ← prod_meshRodTime, ← exp_meshRodAction]
  rfl

end TFIMCKG
