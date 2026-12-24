module
public import TFIMCKG.DisorderedWorldlineVariationLimit
public import TFIMCKG.DisorderedTraceArithmetic
/-! Identify the finite path factor as the trace of the time-ordered
matrix product, so the analytic trace inequality applies to the literal
physical mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical Kronecker Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

def disorderedOrderedPathFactor :
    (n : ℕ)→(Fin (n+1)→Matrix I I ℂ)→I→I→(Fin n→I)→ℂ
  | 0,A,x,y,_ => A 0 x y
  | n+1,A,x,y,w => A 0 x (w 0) * disorderedOrderedPathFactor n (Fin.tail A) (w 0) y (Fin.tail w)

theorem disorderedOrderedProduct_apply (n : ℕ) (A : Fin (n+1)→Matrix I I ℂ) (x y : I) :
    (((List.finRange (n+1)).map A).prod) x y = ∑ w : Fin n→I, disorderedOrderedPathFactor n A x y w := by
  induction n generalizing x with
  | zero => simp [List.finRange_succ,disorderedOrderedPathFactor]
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.prod_cons,List.map_map,Matrix.mul_apply]
    change (∑ z : I, A 0 x z * (((List.finRange (n+1)).map (Fin.tail A)).prod) z y) = _
    simp_rw [ih,Finset.mul_sum]
    let F (p : I×(Fin n→I)) := A 0 x p.1 * disorderedOrderedPathFactor n (Fin.tail A) p.1 y p.2
    change (∑ z,∑ w,F (z,w))=_
    rw [←Fintype.sum_prod_type F]
    exact Fintype.sum_equiv (Fin.consEquiv (fun _=>I)) _ _ (fun _=>rfl)

private theorem disordered_snoc_tail {n : ℕ} (w : Fin (n+1)→I) (v : I) :
    Fin.tail (Fin.snoc (α:=fun _=>I) w v) = Fin.snoc (α:=fun _=>I) (Fin.tail w) v := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [Fin.tail,Fin.succ_last]
  · have he : j.castSucc.succ=j.succ.castSucc := Fin.ext rfl
    change Fin.snoc (α:=fun _=>I) w v j.castSucc.succ =
      Fin.snoc (α:=fun _=>I) (Fin.tail w) v j.castSucc
    rw [he,Fin.snoc_castSucc,Fin.snoc_castSucc]
    rfl

private theorem disorderedOrderedPath_open_product (n : ℕ) (A : Fin (n+1)→Matrix I I ℂ)
    (x y : I) (w : Fin n→I) :
    disorderedOrderedPathFactor n A x y w =
      ∏ i : Fin (n+1),
        A i (Fin.cons (α:=fun _=>I) x (Fin.snoc (α:=fun _=>I) w y) i.castSucc)
          (Fin.cons (α:=fun _=>I) x (Fin.snoc (α:=fun _=>I) w y) i.succ) := by
  induction n generalizing x with
  | zero => simp [disorderedOrderedPathFactor,Fin.snoc_zero]
  | succ n ih =>
    rw [disorderedOrderedPathFactor,Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ]
    have hz : Fin.snoc (α:=fun _=>I) w y 0=w 0 := by
      change Fin.snoc (α:=fun _=>I) w y ((0:Fin (n+1)).castSucc)=w 0
      rw [Fin.snoc_castSucc]
    rw [hz,ih]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [←Fin.succ_castSucc]
    simp only [Fin.cons_succ]
    have htail : Fin.snoc (α:=fun _=>I) w y = Fin.cons (α:=fun _=>I) (w 0)
        (Fin.snoc (α:=fun _=>I) (Fin.tail w) y) := by
      rw [←disordered_snoc_tail]
      calc
        _ = Fin.cons (α:=fun _=>I) (Fin.snoc (α:=fun _=>I) w y 0)
            (Fin.tail (Fin.snoc (α:=fun _=>I) w y)) := (Fin.cons_self_tail _).symm
        _ = _ := by rw [hz]
    rw [htail,Fin.cons_succ]
    rfl

private theorem disordered_fin_castSucc_add_one (n : ℕ) (i : Fin n) :
    i.castSucc + (1 : Fin (n+1))=i.succ := by
  apply Fin.ext
  simp only [Fin.val_add,Fin.val_castSucc,Fin.val_succ]
  have hi := i.isLt
  have ho : (1:Fin (n+1)).val=1 := by
    change 1%(n+1)=1
    exact Nat.mod_eq_of_lt (by omega)
  rw [ho,Nat.mod_eq_of_lt (by omega)]

private theorem disordered_fin_last_add_one (n : ℕ) : (Fin.last n+1 : Fin (n+1))=0 := by
  apply Fin.ext
  simp only [Fin.val_add,Fin.val_last,Fin.val_zero]
  by_cases h : n=0
  · subst n
    decide
  · have ho : (1:Fin (n+1)).val=1 := by
      change 1%(n+1)=1
      exact Nat.mod_eq_of_lt (by omega)
    rw [ho,Nat.mod_self]

theorem disorderedOrderedPath_cyclic_product (n : ℕ) (A : Fin (n+1)→Matrix I I ℂ)
    (x : I) (w : Fin n→I) :
    disorderedOrderedPathFactor n A x x w =
      ∏ i : Fin (n+1), A i (Fin.cons (α:=fun _=>I) x w i) (Fin.cons (α:=fun _=>I) x w (i+1)) := by
  rw [disorderedOrderedPath_open_product,Fin.cons_snoc_eq_snoc_cons]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.snoc_castSucc]
  refine Fin.lastCases ?_ (fun j=>?_) i
  · rw [disordered_fin_last_add_one]
    simp [Fin.succ_last]
  · have he : j.castSucc.succ=j.succ.castSucc := Fin.ext rfl
    rw [disordered_fin_castSucc_add_one,he,Fin.snoc_castSucc]

theorem disorderedOrderedProduct_trace (n : ℕ) (A : Fin (n+1)→Matrix I I ℂ) :
    (((List.finRange (n+1)).map A).prod).trace =
      ∑ w : Fin (n+1)→I, ∏ i, A i (w i) (w (i+1)) := by
  unfold Matrix.trace Matrix.diag
  simp_rw [disorderedOrderedProduct_apply,disorderedOrderedPath_cyclic_product]
  let F (p : I×(Fin n→I)) := ∏ i : Fin (n+1), A i
    (Fin.cons (α:=fun _=>I) p.1 p.2 i) (Fin.cons (α:=fun _=>I) p.1 p.2 (i+1))
  change (∑ z,∑ w,F (z,w))=_
  rw [←Fintype.sum_prod_type F]
  exact Fintype.sum_equiv (Fin.consEquiv (fun _=>I)) _ _ (fun _=>rfl)

end TFIMCKG
