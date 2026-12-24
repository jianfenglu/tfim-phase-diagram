module
public import TFIMCKG.DisorderedPathBridgeExact
public import Mathlib.Logic.Equiv.Fin.Basic
/-! The exact chart from actual cyclic fine indices to coarse columns
and their intervening bridges. The final step of every interval, including
the last interval, goes to the next sampled spin. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Classical

def disorderedTimeIndex {m n : ℕ} (j : Fin m) (k : Fin (n+1)) : Fin (m*(n+1)) :=
  finProdFinEquiv (j,k)

private theorem disorderedFinAddOneValue {m : ℕ} [NeZero m] (j : Fin m) :
    (j+1).val=(j.val+1)%m := by
  simp only [Fin.val_add,Fin.val_one']
  simpa only [Nat.mod_eq_of_lt j.isLt] using (Nat.add_mod j.val 1 m).symm

variable {m n : ℕ} [NeZero m]

private local instance : NeZero (m*(n+1)) := ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩

theorem disorderedTimeIndex_succ (j : Fin m) (k : Fin n) :
    disorderedTimeIndex j k.castSucc + 1=disorderedTimeIndex j k.succ := by
  apply Fin.ext
  rw [disorderedFinAddOneValue]
  change (k.val+(n+1)*j.val+1)%(m*(n+1))=k.val+1+(n+1)*j.val
  have hj := (disorderedTimeIndex j k.succ).isLt
  change k.val+1+(n+1)*j.val < m*(n+1) at hj
  rw [show k.val+(n+1)*j.val+1=k.val+1+(n+1)*j.val by omega, Nat.mod_eq_of_lt hj]

theorem disorderedTimeIndex_wrap (j : Fin m) :
    disorderedTimeIndex j (Fin.last n) + 1=disorderedTimeIndex (j+1) (0 : Fin (n+1)) := by
  apply Fin.ext
  rw [disorderedFinAddOneValue]
  change ((Fin.last n).val+(n+1)*j.val+1)%(m*(n+1))=
    ((0:Fin (n+1)).val+(n+1)*(j+1).val)
  simp only [Fin.val_last,Fin.val_zero,zero_add]
  rw [disorderedFinAddOneValue, Nat.mul_comm m (n+1),←Nat.mul_mod_mul_left]
  congr 1
  ring

def disorderedPathChart {S : Type*} (σ : Fin m→S) (w : Fin m→Fin n→S)
    (i : Fin (m*(n+1))) : S :=
  let p := finProdFinEquiv.symm i
  Fin.cons (α:=fun _=>S) (σ p.1) (w p.1) p.2

theorem disorderedPathChart_index {S : Type*} (σ : Fin m→S) (w : Fin m→Fin n→S)
    (j : Fin m) (k : Fin (n+1)) :
    disorderedPathChart σ w (disorderedTimeIndex j k)=
      Fin.cons (α:=fun _=>S) (σ j) (w j) k := by
  simp [disorderedPathChart,disorderedTimeIndex]

theorem disorderedPathChart_product {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (K : Matrix S S R) (σ : Fin m→S) (w : Fin m→Fin n→S) :
    (∏ i : Fin (m*(n+1)),K (disorderedPathChart σ w i) (disorderedPathChart σ w (i+1))) =
    ∏ j,matrixPathWeight K n (σ j) (σ (j+1)) (w j) := by
  rw [← Fintype.prod_equiv (finProdFinEquiv : Fin m × Fin (n+1) ≃ _) _
    (fun i=>K (disorderedPathChart σ w i) (disorderedPathChart σ w (i+1))) (fun p=>rfl)]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro j _
  rw [matrixPathWeight_eq_openProduct,Fin.cons_snoc_eq_snoc_cons]
  apply Finset.prod_congr rfl
  intro k _
  rw [Fin.snoc_castSucc]
  refine Fin.lastCases ?_ (fun l=> ?_) k
  · change K (disorderedPathChart σ w (disorderedTimeIndex j (Fin.last n)))
        (disorderedPathChart σ w (disorderedTimeIndex j (Fin.last n)+1)) = _
    rw [disorderedTimeIndex_wrap]; simp [disorderedPathChart_index,Fin.succ_last]
  · change K (disorderedPathChart σ w (disorderedTimeIndex j l.castSucc))
        (disorderedPathChart σ w (disorderedTimeIndex j l.castSucc+1)) = _
    rw [disorderedTimeIndex_succ,disorderedPathChart_index,disorderedPathChart_index]
    have he : l.castSucc.succ = l.succ.castSucc := Fin.ext rfl
    rw [he,Fin.snoc_castSucc]

theorem disorderedPathChart_bijective {S : Type*} :
    Function.Bijective (fun (p : (Fin m→S) × (Fin m→Fin n→S))=>disorderedPathChart p.1 p.2) := by
  let inv (v : Fin (m*(n+1))→S) : (Fin m→S) × (Fin m→Fin n→S) :=
    (fun j => v (disorderedTimeIndex j 0), fun j k => v (disorderedTimeIndex j k.succ))
  use ?_,?_
  · have hi : Function.LeftInverse inv (fun p=>disorderedPathChart p.1 p.2) := by
      intro p
      ext i <;> simp [inv,disorderedPathChart_index]
    exact hi.injective
  · have hs : Function.RightInverse inv (fun p=>disorderedPathChart p.1 p.2) := by
      intro v
      funext i
      let p := finProdFinEquiv.symm i
      have he : disorderedTimeIndex p.1 p.2=i := finProdFinEquiv.apply_symm_apply i
      change disorderedPathChart (inv v).1 (inv v).2 i=v i
      rw [←he,disorderedPathChart_index]
      refine Fin.cases ?_ (fun k=> ?_) p.2 <;> simp [inv]
    exact hs.surjective

end TFIMCKG
