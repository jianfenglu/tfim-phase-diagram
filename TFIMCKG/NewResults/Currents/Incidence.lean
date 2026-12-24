module

public import TFIMCKG.OrderedEdwardsSokal
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Basic

/-!
# Binary incidence on an edge-indexed multigraph

Appendix I.2, p. 108, L4546, and I.6, p. 115, L4751.
Take `E` to be the type of labeled occurrences or the final edge set. The
unwired clusters with every edge present include all isolated vertices.
An occurrence contributes once at each end, so a loop contributes zero.
-/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Classical

variable {V E : Type*} [Fintype E]

/-- Sum binary labels over the fibers of a function. -/
def binaryFiberSum (p : E → V) : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  LinearMap.lsum (ZMod 2) (fun _ => ZMod 2) (ZMod 2)
    (fun e => LinearMap.single (ZMod 2) (fun _ => ZMod 2) (p e))

theorem binaryFiberSum_apply [DecidableEq V] (p : E → V) (x : E → ZMod 2) (v : V) :
    binaryFiberSum p x v = ∑ e with p e = v, x e := by
  simp only [binaryFiberSum, LinearMap.lsum_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, Finset.sum_apply,
    Pi.single_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : p e = v
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem binaryFiberSum_single [DecidableEq E] [DecidableEq V] (p : E → V) (e : E) (a : ZMod 2) :
    binaryFiberSum p (Pi.single e a) = Pi.single (p e) a := by
  funext v
  rw [binaryFiberSum_apply]
  simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
    true_and]
  simp only [eq_comm]

variable (src dst : E → V)

/-- Binary incidence sends each edge label to both of its endpoints. -/
def binaryIncidence : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  binaryFiberSum src + binaryFiberSum dst

theorem binaryIncidence_apply [DecidableEq V] (x : E → ZMod 2) (v : V) :
    binaryIncidence src dst x v =
      (∑ e with src e = v, x e) + ∑ e with dst e = v, x e := by
  rw [binaryIncidence, LinearMap.add_apply, Pi.add_apply, binaryFiberSum_apply,
    binaryFiberSum_apply]

theorem binaryIncidence_single [DecidableEq E] [DecidableEq V] (e : E) (a : ZMod 2) :
    binaryIncidence src dst (Pi.single e a) =
      Pi.single (src e) a + Pi.single (dst e) a := by
  rw [binaryIncidence, LinearMap.add_apply, binaryFiberSum_single, binaryFiberSum_single]

/-- A pair of equal charges in one component is the boundary of an edge assignment. -/
theorem single_sub_single_mem_range_binaryIncidence (a : ZMod 2) {u v : V}
    (h : fkIntrinsicConnected src dst (fun _ => true) u v) :
    Pi.single u a - Pi.single v a ∈ (binaryIncidence src dst).range := by
  induction h with
  | rel u v huv =>
    obtain ⟨e, _, rfl, rfl⟩ := huv
    exact ⟨Pi.single e a, (binaryIncidence_single src dst e a).trans
      (ZModModule.sub_eq_add _ _).symm⟩
  | refl u =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | symm u v _ ih =>
    rw [← neg_sub]
    exact Submodule.neg_mem _ ih
  | trans u v w _ _ h₁ h₂ =>
    simpa only [sub_add_sub_cancel] using Submodule.add_mem _ h₁ h₂

variable [Fintype V]

omit [Fintype E] in
/-- Component sums are independent since a charge can be put at a representative. -/
theorem binaryFiberSum_cluster_surjective :
    Function.Surjective (binaryFiberSum (Quotient.mk (fkClusterSetoid src dst (fun _ => true)))) := by
  have h : (binaryFiberSum (Quotient.mk (fkClusterSetoid src dst (fun _ => true)))).comp (binaryFiberSum Quotient.out) = LinearMap.id := by
    apply LinearMap.pi_ext
    intro c a
    rw [LinearMap.comp_apply, binaryFiberSum_single, binaryFiberSum_single,
      Quotient.out_eq, LinearMap.id_apply]
  exact fun b => ⟨binaryFiberSum Quotient.out b, DFunLike.congr_fun h b⟩

/-- The image consists exactly of the assignments with zero component sums. -/
theorem range_binaryIncidence :
    (binaryIncidence src dst).range = (binaryFiberSum (Quotient.mk (fkClusterSetoid src dst (fun _ => true)))).ker := by
  apply le_antisymm
  · rw [LinearMap.range_le_ker_iff]
    apply LinearMap.pi_ext
    intro e a
    have he : (Quotient.mk (fkClusterSetoid src dst (fun _ => true))) (src e) = (Quotient.mk (fkClusterSetoid src dst (fun _ => true))) (dst e) :=
      Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl, rfl⟩)
    rw [LinearMap.comp_apply, binaryIncidence_single, map_add, binaryFiberSum_single,
      binaryFiberSum_single, he, ZModModule.add_self, LinearMap.zero_apply]
  · intro b hb
    rw [LinearMap.mem_ker] at hb
    -- Move each vertex charge to its component representative. There the charges cancel.
    have h :
        ∑ v, (Pi.single v (b v) -
          binaryFiberSum Quotient.out (binaryFiberSum (Quotient.mk (fkClusterSetoid src dst (fun _ => true))) (Pi.single v (b v)))) ∈
            (binaryIncidence src dst).range := by
      apply Submodule.sum_mem
      intro v _
      rw [binaryFiberSum_single, binaryFiberSum_single]
      exact single_sub_single_mem_range_binaryIncidence src dst (b v)
        (Relation.EqvGen.symm _ _ (Quotient.mk_out (s := (fkClusterSetoid src dst (fun _ => true))) v))
    rwa [Finset.sum_sub_distrib, ← map_sum, ← map_sum, Finset.univ_sum_single,
      hb, map_zero, sub_zero] at h

/-- The affine incidence equations are solvable exactly when every component
has zero total charge. -/
theorem exists_binaryIncidence_eq_iff (b : V → ZMod 2) :
    (∃ x, binaryIncidence src dst x = b) ↔
      ∀ c : Quotient (fkClusterSetoid src dst (fun _ => true)), (∑ v with (Quotient.mk (fkClusterSetoid src dst (fun _ => true))) v = c, b v) = 0 := by
  rw [← LinearMap.mem_range, range_binaryIncidence, LinearMap.mem_ker, funext_iff]
  simp only [binaryFiberSum_apply, Pi.zero_apply]

/-- Rank plus the number of support components equals the number of vertices. -/
theorem finrank_range_binaryIncidence_add_card :
    Module.finrank (ZMod 2) (binaryIncidence src dst).range +
      Fintype.card (Quotient (fkClusterSetoid src dst (fun _ => true))) = Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker (binaryFiberSum (Quotient.mk (fkClusterSetoid src dst (fun _ => true))))
  rw [LinearMap.range_eq_top.mpr (binaryFiberSum_cluster_surjective src dst), finrank_top,
    Module.finrank_pi, Module.finrank_pi, add_comm, ← range_binaryIncidence] at h
  exact h

/-- Rank of binary incidence on any finite multigraph. -/
theorem finrank_range_binaryIncidence :
    Module.finrank (ZMod 2) (binaryIncidence src dst).range =
      Fintype.card V - Fintype.card (Quotient (fkClusterSetoid src dst (fun _ => true))) :=
  Nat.eq_sub_of_add_eq (finrank_range_binaryIncidence_add_card src dst)

/-- Dimension of the binary cycle space. The sum precedes natural subtraction. -/
theorem finrank_ker_binaryIncidence :
    Module.finrank (ZMod 2) (binaryIncidence src dst).ker =
      Fintype.card E + Fintype.card (Quotient (fkClusterSetoid src dst (fun _ => true))) - Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker (binaryIncidence src dst)
  rw [Module.finrank_pi] at h
  have hr := finrank_range_binaryIncidence_add_card src dst
  omega

/-- Number of even edge assignments, as used for a final edge set at L4751. -/
theorem card_ker_binaryIncidence :
    Fintype.card (binaryIncidence src dst).ker =
      2 ^ (Fintype.card E + Fintype.card (Quotient (fkClusterSetoid src dst (fun _ => true))) - Fintype.card V) := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, finrank_ker_binaryIncidence]

/-- The count of labeled allocations in the affine problem at L4546. -/
theorem card_binaryIncidence_fiber (b : V → ZMod 2) :
    Fintype.card {x // binaryIncidence src dst x = b} =
      if ∀ c : Quotient (fkClusterSetoid src dst (fun _ => true)), (∑ v with (Quotient.mk (fkClusterSetoid src dst (fun _ => true))) v = c, b v) = 0 then
        2 ^ (Fintype.card E + Fintype.card (Quotient (fkClusterSetoid src dst (fun _ => true))) - Fintype.card V)
      else 0 := by
  split
  next h =>
    obtain ⟨x, rfl⟩ := (exists_binaryIncidence_eq_iff src dst b).mpr h
    rw [← card_ker_binaryIncidence]
    exact Fintype.card_congr ((binaryIncidence src dst).toAddMonoidHom.fiberEquivKer x)
  next h =>
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun x => h ((exists_binaryIncidence_eq_iff src dst b).mp ⟨x.val, x.property⟩)⟩

end TFIMCKG
