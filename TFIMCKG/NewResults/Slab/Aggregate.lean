module

public import TFIMCKG.NewResults.Slab.Local

/-!
# Averaging over first contacts

The contact mass depends only on the exterior coloring. We may therefore
sum the local comparison separately for each contact pair before
reassembling the connections to the original terminals.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

private theorem slab_weighted_swap {P I : Type} [Fintype P] [Fintype I]
    (w : P → ℝ) (f : I → ℝ) (F : P → I → ℝ) :
    ∑ p, w p * ∑ i, f i * F p i = ∑ i, f i * ∑ p, w p * F p i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem slab_weighted_comparison {P I : Type} [Fintype P] [Fintype I]
    {w R S : P → ℝ} {f : I → ℝ} {A B D : ℝ} (F G : P → I → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hf : ∀ i, 0 ≤ f i) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hu : ∀ p, R p ≤ A * ∑ i, f i * F p i)
    (hl : ∀ p, ∑ i, f i * G p i ≤ B * S p)
    (hc : ∀ i, ∑ p, w p * F p i ≤ D * ∑ p, w p * G p i) :
    ∑ p, w p * R p ≤ (A * D * B) * ∑ p, w p * S p := by
  have he (v : ℝ) (W : P → ℝ) :
      (∑ p, w p * (v * W p)) = v * ∑ p, w p * W p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have hi (v : ℝ) (W : I → ℝ) :
      (∑ i, f i * (v * W i)) = v * ∑ i, f i * W i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  refine (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hu p) (hw p)).trans ?_
  rw [he, slab_weighted_swap w f F, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hf i)).trans ?_
  rw [hi, ← slab_weighted_swap w f G, ← he B]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (hl p) (hw p)) hD

variable {L M : ℕ} {b : Boundary} {i j : Site L} {q D : ℝ}
  {J : FKTrotterEdge L M b → ℝ} {T : Finset (Fin (M+1))}

def slabMatchSum (i j : Site L) (J : FKTrotterEdge L M b → ℝ)
    (T : Finset (Fin (M+1))) (c : SpinConfig (FKTrotterVertex L M))
    (h : Bool) (a z : FKTrotterVertex L M) : ℝ :=
  ∑ t ∈ T, replicaMatch fkTrotterSrc fkTrotterDst J c h a z (i,t) (j,t)

theorem slabMatchSum_nonneg (i j : Site L) (hJ : ∀ e, 0 ≤ J e)
    (T : Finset (Fin (M+1))) (c : SpinConfig (FKTrotterVertex L M))
    (h : Bool) (a z : FKTrotterVertex L M) : 0 ≤ slabMatchSum i j J T c h a z :=
  Finset.sum_nonneg fun _ _ => replicaMatch_nonneg _ _ hJ _ _ _ _ _ _

theorem SlabLocalEstimate.aggregate (H : SlabLocalEstimate i j J T q D)
    (hD : 0 ≤ D) (hq : 0 < q) (hJ : ∀ e, 0 ≤ J e)
    (c : SpinConfig (FKTrotterVertex L M)) (h : Bool) (a z : FKTrotterVertex L M) :
    ∑ p, slabTraceMass q p * slabMatchSum i j J Finset.univ (slabPaint i j c p) h a z ≤
      8 * D * (1 + replicaCrossCost fkTrotterSrc fkTrotterDst (slabExterior i j) J)^2 *
        ∑ p, slabTraceMass q p * slabMatchSum i j J T (slabPaint i j c p) h a z := by
  let A := slabExterior (M := M) i j
  let I := ReplicaPort (fkTrotterSrc (b := b)) fkTrotterDst A
  let x : FKTrotterVertex L M := (i,0)
  have hx : x ∉ A := fun ha => ha.1 rfl
  let v := replicaPortVertex (fkTrotterSrc (b := b)) fkTrotterDst A x
  let m := replicaPortMass fkTrotterSrc fkTrotterDst A J
  let f (k : I × I) := m c h a k.1 * m c (!h) z k.2
  let C := slabPaint i j c
  let F (p : SlabTraces M) (k : I × I) := (↑(M+1 : ℕ) : ℝ) *
    (if C p (v a k.1) = h ∧ C p (v z k.2) = !h then 1 else 0)
  let G (p : SlabTraces M) (k : I × I) :=
    slabLocalSum i j J T (C p) h (v a k.1) (v z k.2)
  have hf (k : I × I) : 0 ≤ f k := mul_nonneg
    (replicaPortMass_nonneg _ _ A hJ c h a k.1) (replicaPortMass_nonneg _ _ A hJ c (!h) z k.2)
  refine slab_weighted_comparison (f := f) F G (fun p => (slabTraceMass_pos hq p).le)
    hf (by norm_num) hD ?_ ?_ ?_
  · intro p
    let W (k : I × I) := if C p (v a k.1) = h ∧ C p (v z k.2) = !h then (1:ℝ) else 0
    have h₁ (t : Fin (M+1)) : replicaMatch fkTrotterSrc fkTrotterDst J (C p)
        h a z (i,t) (j,t) ≤ 8 * ∑ k, f k * W k := by
      rw [Fintype.sum_prod_type]
      have hu := replicaMatch_le_ports fkTrotterSrc fkTrotterDst A hJ (C p) h x a z
        (show (i,t) ∉ A from fun h => h.1 rfl) (show (j,t) ∉ A from fun h => h.2 rfl)
      simpa only [C,replicaPortMass_congr _ _ A J (slabPaint_eqOn i j c p)] using hu
    refine (Finset.sum_le_sum (s := Finset.univ) fun t _ => h₁ t).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
      Finset.mul_sum]
    exact congrArg (8 * ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)
  · intro p
    have h₂ (t : Fin (M+1)) : ∑ k : I × I, f k *
        replicaMatch fkTrotterSrc fkTrotterDst (simonInsideWeight fkTrotterSrc fkTrotterDst Aᶜ J)
          (C p) h (v a k.1) (v z k.2) (i,t) (j,t) ≤
          (1 + replicaCrossCost fkTrotterSrc fkTrotterDst A J)^2 *
            replicaMatch fkTrotterSrc fkTrotterDst J (C p) h a z (i,t) (j,t) := by
      rw [Fintype.sum_prod_type]
      have hl := replicaPorts_le_match fkTrotterSrc fkTrotterDst A hJ (C p) h x a z (i,t) (j,t)
      simpa only [C,replicaPortMass_congr _ _ A J (slabPaint_eqOn i j c p)] using hl
    simp only [G,slabLocalSum,slabMatchSum,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun t _ => h₂ t
  · intro k
    refine le_trans (le_of_eq ?_) (H c h (v a k.1) (v z k.2)
      (replicaPortVertex_notMem _ _ A hx a k.1) (replicaPortVertex_notMem _ _ A hx z k.2))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end TFIMCKG
