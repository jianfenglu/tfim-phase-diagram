module

public import TFIMCKG.NewResults.Currents.Tori
public import TFIMCKG.NewResults.Currents.Contact
import TFIMCKG.OrderedGhostStripTransport

/-!
# Equality of the axial cover partitions

Appendix I.3.2, pp. 110–111, L4610–4614. Exchange coordinates on
the ordinary square. On the diagonal cover reflect the second coordinate,
so the vertical edges reverse orientation. At a vertical wrap the new
origin belongs to the opposite sheet, interchanging the two seam tests.
-/

public section
namespace TFIMCKG.SpatialGrid

private theorem sheetPartition_zero_iso {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (s d : E → V) (J : E → ℝ) (p q : E → Bool) (ev : Equiv.Perm V) (ee : Equiv.Perm E)
    (hi : orderedIncidenceIso ev ee s d s d) (hJ : ∀ e, J e = J (ee e))
    (hp : ∀ e, p e = q (ee e)) :
    sheetPartition s d J p 0 0 = sheetPartition s d J q 0 0 := by
  let F := Equiv.arrowCongr ev (Equiv.refl Bool)
  have hF (x : SpinConfig V) (i : V) : F x (ev i) = x i := by simp [F]
  unfold sheetPartition
  refine Fintype.sum_equiv F _ _ fun x => Fintype.sum_equiv F _ _ fun y => ?_
  simp only [sheetPairWeight, Pi.zero_apply, add_zero, sub_zero, zero_mul, Finset.sum_const_zero]
  refine congrArg Real.exp (Fintype.sum_equiv ee _ _ fun e => ?_)
  rw [hJ e, hp e]
  rcases hi e with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · rw [← hs, ← hd, hF, hF, hF, hF]
  · rw [← hs, ← hd, hF, hF, hF, hF]
    split <;> ring

private theorem spatialSeam_iso {R : Type} [Fintype R] [DecidableEq R]
    (G : SpatialGrid R) (K g : ℝ) (M : ℕ) (p q : R ⊕ R → Bool)
    (ev : Equiv.Perm R) (ee : Equiv.Perm (R ⊕ R))
    (hi : orderedIncidenceIso ev ee src G.dst src G.dst) (hp : ∀ e, p e = q (ee e)) :
    sheetPartition (graphFKSrc src) (graphFKDst G.dst)
        (graphFKCoupling M (fun _ => K) g) (spatialSeam p) 0 0 =
      sheetPartition (graphFKSrc src) (graphFKDst G.dst)
        (graphFKCoupling M (fun _ => K) g) (spatialSeam q) 0 0 := by
  refine sheetPartition_zero_iso _ _ _ _ _ _ _
    (orderedMeshIncidenceIso M ev ee _ _ _ _ hi) ?_ ?_
  · rintro (⟨e,t⟩ | ⟨r,t⟩) <;> rfl
  · rintro (⟨e,t⟩ | ⟨r,t⟩)
    · exact hp e
    · rfl

/-- Exchange horizontal and vertical coordinates, preserving the time label. -/
theorem square_axes (K g : ℝ) (M L : ℕ) [NeZero L] :
    sheetPartition (graphFKSrc src) (graphFKDst (square L).dst)
        (graphFKCoupling M (fun _ => K) g) (spatialSeam squareP) 0 0 =
      sheetPartition (graphFKSrc src) (graphFKDst (square L).dst)
        (graphFKCoupling M (fun _ => K) g) (spatialSeam squareQ) 0 0 := by
  let ev := Equiv.prodComm (Fin L) (Fin L)
  let ee := (Equiv.sumCongr ev ev).trans (Equiv.sumComm _ _)
  refine spatialSeam_iso (square L) K g M squareP squareQ ev ee ?_ ?_
  · rintro (⟨i,j⟩ | ⟨i,j⟩) <;> exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨i,j⟩ | ⟨i,j⟩) <;> rfl

private theorem wrap_rev_finRotate {L : ℕ} [NeZero L] (j : Fin L) :
    wrap (finRotate L j).rev = wrap j := by
  rw [Bool.eq_iff_iff, wrap_eq_true_iff, wrap_eq_true_iff, finRotate_apply, Fin.rev_add,
    sub_eq_iff_eq_add, neg_add_cancel, Fin.rev_eq_iff]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [Fin.rev_zero, ← Fin.neg_last n, neg_neg]

/-- Reflect the second coordinate on both sheets. A reversed vertical
edge starts at the reflected destination of the original edge. -/
theorem diamond_axes (K g : ℝ) (M L : ℕ) [NeZero L] :
    sheetPartition (graphFKSrc src) (graphFKDst (diamond L).dst)
        (graphFKCoupling M (fun _ => K) g) (spatialSeam diamondP) 0 0 =
      sheetPartition (graphFKSrc src) (graphFKDst (diamond L).dst)
        (graphFKCoupling M (fun _ => K) g) (spatialSeam diamondQ) 0 0 := by
  let ev : Equiv.Perm (CylinderVertex L L × Bool) :=
    Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) Fin.revPerm) (Equiv.refl _)
  let ee := Equiv.sumCongr ev ((diamond L).Y.trans ev)
  refine spatialSeam_iso (diamond L) K g M diamondP diamondQ ev ee ?_ ?_
  · rintro (⟨⟨i,j⟩,b⟩ | ⟨⟨i,j⟩,b⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨?_, rfl⟩
      change ((i,j.rev),b) =
        ((i, finRotate L (finRotate L j).rev), (b ^^ wrap j) ^^ wrap (finRotate L j).rev)
      rw [wrap_rev_finRotate, finRotate_apply, finRotate_apply, Fin.rev_add, sub_add_cancel,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rintro (⟨⟨i,j⟩,b⟩ | ⟨⟨i,j⟩,b⟩)
    · rfl
    · change (wrap j && b) = (wrap (finRotate L j).rev && !(b ^^ wrap j))
      rw [wrap_rev_finRotate]
      cases wrap j <;> cases b <;> rfl

end TFIMCKG.SpatialGrid
