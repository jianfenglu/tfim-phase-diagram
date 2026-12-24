module
public import TFIMCKG.DisorderedWorldlineReadout
public import TFIMCKG.DisorderedSameMeshMarginal
/-! Marked analogue of the same-mesh path projection. Summing an
unread spin path while keeping an exterior seam insertion produces
the exact projected transfer with that same insertion tensored by
the identity on the newly unexpanded spins. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical Matrix Kronecker Matrix.Norms.Operator

variable {A B E : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

private theorem disorderedProjectedOpen_product (n : ℕ)
    (D : Fin (n+1)→B→Matrix E E ℂ) (T : Matrix B B ℂ)
    (x y : E) (a b : B) (z : Fin n→E) (c : Fin n→B) :
    disorderedOrderedPathFactor n (fun j=>disorderedMeshFactor (D j) T) (x,a) (y,b)
      (fun j=>(z j,c j)) =
    disorderedOrderedPathFactor n (fun j=>D j (Fin.cons (α:=fun _=>B) a c j)) x y z *
      matrixPathWeight T n a b c := by
  induction n generalizing x a with
  | zero =>
    simp [disorderedOrderedPathFactor,matrixPathWeight,disorderedMeshFactor_entry]
  | succ n ih =>
    rw [disorderedOrderedPathFactor,disorderedMeshFactor_entry,
      disorderedOrderedPathFactor,matrixPathWeight]
    change (D 0 a x (z 0) * T a (c 0)) *
      disorderedOrderedPathFactor n (fun j=>disorderedMeshFactor (D j.succ) T)
        (z 0,c 0) (y,b) (fun j=>(Fin.tail z j,Fin.tail c j)) =
      (D 0 a x (z 0) *
        disorderedOrderedPathFactor n (fun j=>D j.succ (c j)) (z 0) y (Fin.tail z)) *
        (T a (c 0) * matrixPathWeight T n (c 0) b (Fin.tail c))
    rw [ih (fun j=>D j.succ) (z 0) (c 0) (Fin.tail z) (Fin.tail c)]
    have hC : Fin.cons (α:=fun _=>B) (c 0) (Fin.tail c)=c := Fin.cons_self_tail c
    rw [hC]
    ring

set_option maxHeartbeats 500000 in
theorem disorderedMeshMarkedProjection (P : Finset A) (D : SpinConfig A→Matrix E E ℂ)
    (T : SpinCutMatrix (SpinOutside P)) (O : Matrix E E ℂ) {M : ℕ}
    (a : Fin (M+1)→SpinConfig P) :
    disorderedMeshExteriorMarked (disorderedProjectedExteriorTransfer P D T)
      (O ⊗ₖ (1:SpinCutMatrix (SpinOutside P))) a =
      ∑ b : Fin (M+1)→SpinConfig (SpinOutside P),
        disorderedMeshTransverseWeight T b *
        disorderedMeshExteriorMarked D O (disorderedPathJoin P a b) := by
  let B := SpinConfig (SpinOutside P)
  let e : (Fin (M+1)→E×B) ≃ (Fin (M+1)→B) × (Fin (M+1)→E) :=
    ⟨fun z=>(fun j=>(z j).2,fun j=>(z j).1),fun p j=>(p.2 j,p.1 j),
      fun z=>by funext j;exact Prod.eta (z j),fun _=>rfl⟩
  let H (x : E) (c : B) (b : Fin (M+1)→B) (z : Fin (M+1)→E) :=
    (O x (z 0) * (if c=b 0 then 1 else 0)) *
      (disorderedExteriorOpenWeight D M (disorderedPathJoin P a b 0)
        (Fin.tail (disorderedPathJoin P a b)) (z 0) x (Fin.tail z) *
      matrixPathWeight T M (b 0) c (Fin.tail b))
  have hSum (x : E) (c : B) :
      (∑ z : Fin (M+1)→E×B,
        (O ⊗ₖ (1:Matrix B B ℂ)) (x,c) (z 0) *
          disorderedExteriorOpenWeight (disorderedProjectedExteriorTransfer P D T) M
            (a 0) (Fin.tail a) (z 0) (x,c) (Fin.tail z)) =
      ∑ b : Fin (M+1)→B,∑ z : Fin (M+1)→E,H x c b z := by
    rw [←Fintype.sum_prod_type (fun p=>H x c p.1 p.2)]
    apply Fintype.sum_equiv e
    intro z
    let q := (e z).1
    let z' := (e z).2
    have hW :
      disorderedExteriorOpenWeight (disorderedProjectedExteriorTransfer P D T) M
        (a 0) (Fin.tail a) (z 0) (x,c) (Fin.tail z) =
      disorderedExteriorOpenWeight D M (disorderedPathJoin P a q 0)
        (Fin.tail (disorderedPathJoin P a q)) (z' 0) x (Fin.tail z') *
        matrixPathWeight T M (q 0) c (Fin.tail q) := by
      rw [disorderedExteriorOpen_eq_ordered _ M a,
        disorderedExteriorOpen_eq_ordered _ M (disorderedPathJoin P a q)]
      change disorderedOrderedPathFactor M
        (fun j=>disorderedMeshFactor (fun b=>D ((spinRegisterSplit P).symm (a j,b))) T)
        (z' 0,q 0) (x,c) (fun j=>(Fin.tail z' j,Fin.tail q j)) = _
      rw [disorderedProjectedOpen_product]
      rw [Fin.cons_self_tail]
      rfl
    rw [hW,Matrix.kronecker_apply,Matrix.one_apply]
    rfl
  unfold disorderedMeshExteriorMarked
  rw [Fintype.sum_prod_type]
  trans (∑ x : E,∑ c : B,∑ b : Fin (M+1)→B,∑ z : Fin (M+1)→E,H x c b z)
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro c _
    exact hSum x c
  have hReorder :
      (∑ x : E,∑ c : B,∑ b : Fin (M+1)→B,∑ z : Fin (M+1)→E,H x c b z)=
      ∑ b : Fin (M+1)→B,∑ x : E,∑ z : Fin (M+1)→E,∑ c : B,H x c b z := by
    calc
      _ = ∑ x : E,∑ b : Fin (M+1)→B,∑ c : B,∑ z : Fin (M+1)→E,H x c b z := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = ∑ b : Fin (M+1)→B,∑ x : E,∑ c : B,∑ z : Fin (M+1)→E,H x c b z := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
  rw [hReorder]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (b 0)]
  · have hb : Fin.cons (α:=fun _=>B) (b 0) (Fin.tail b)=b := Fin.cons_self_tail b
    have ht : disorderedMeshTransverseWeight T b=matrixPathWeight T M (b 0) (b 0) (Fin.tail b) := by
      conv_lhs => rw [←hb]
      exact (matrixPathWeight_eq_cyclicProduct T M (b 0) (Fin.tail b)).symm
    rw [ht]
    unfold H
    simp only [ite_true,mul_one]
    ring
  · intro c _ hc
    simp [H,hc]
  · simp

end TFIMCKG
