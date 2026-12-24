module
public import TFIMCKG.DisorderedPathMeshConditional
/-! An opposite pair of sampled endpoint signs consumes at least one
physical flip in its interval. Distinct sampled intervals are disjoint
as sets of fine transitions, including the seam. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {m n : ℕ} [NeZero m]
private local instance : NeZero (m*(n+1)) := ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩

def disorderedCyclicFlip {q : ℕ} [NeZero q] (v : Fin q→Bool) : ℝ :=
  ∑ i, if v i ≠ v (i+1) then 1 else 0

omit [NeZero m] in
private theorem openFlip_le_endpoints (b : Fin (n+2)→Bool) :
    (if b 0≠b (Fin.last (n+1)) then (1:ℝ) else 0) ≤
      ∑ i : Fin (n+1), if b i.castSucc≠b i.succ then 1 else 0 := by
  by_cases h : b 0=b (Fin.last (n+1))
  · simp only [h,ne_eq,not_true_eq_false,ite_false]
    exact Finset.sum_nonneg (fun i _=>by split <;> norm_num)
  · have hv : ∃ i : Fin (n+1), b i.castSucc ≠ b i.succ := by
      by_contra! ha
      have hb (i : Fin (n+2)) : b i=b 0 := by
        induction i using Fin.induction with
        | zero => rfl
        | succ i ih => exact (ha i).symm.trans ih
      exact h (hb _).symm
    obtain ⟨i,hi⟩ := hv
    simp only [h,ne_eq,not_false_eq_true,ite_true]
    have hh := Finset.single_le_sum (s:=Finset.univ)
       (f:=fun i : Fin (n+1)=>if b i.castSucc≠b i.succ then (1:ℝ) else 0)
       (fun j _=>by split <;> norm_num) (Finset.mem_univ i)
    simpa only [if_pos hi] using hh

theorem disorderedPathChart_flip_bound (σ : Fin m→Bool) (w : Fin m→Fin n→Bool) :
    disorderedCyclicFlip σ ≤ disorderedCyclicFlip (disorderedPathChart σ w) := by
  unfold disorderedCyclicFlip
  rw [← Fintype.sum_equiv (finProdFinEquiv : Fin m × Fin (n+1) ≃ _) _
    (fun i=>if disorderedPathChart σ w i ≠ disorderedPathChart σ w (i+1) then (1:ℝ) else 0)
    (fun p=>rfl),Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro j _
  let p := Fin.cons (α:=fun _=>Bool) (σ j) (w j)
  let b := Fin.snoc (α:=fun _=>Bool) p (σ (j+1))
  have hzero : b 0=σ j := by
    change Fin.snoc (α:=fun _=>Bool) p (σ (j+1)) ((0:Fin (n+1)).castSucc)=σ j
    rw [Fin.snoc_castSucc]; rfl
  have hlast : b (Fin.last (n+1))=σ (j+1) := Fin.snoc_last _ _
  rw [←hzero,←hlast]
  apply (openFlip_le_endpoints b).trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k _
  change (if b k.castSucc≠b k.succ then (1:ℝ) else 0)=
    if disorderedPathChart σ w (disorderedTimeIndex j k) ≠
      disorderedPathChart σ w (disorderedTimeIndex j k+1) then (1:ℝ) else 0
  have hin : b k.castSucc=disorderedPathChart σ w (disorderedTimeIndex j k) := by
    rw [disorderedPathChart_index]; exact Fin.snoc_castSucc _ _ _
  have hout : b k.succ=disorderedPathChart σ w (disorderedTimeIndex j k+1) := by
    refine Fin.lastCases ?_ (fun i=> ?_) k
    · rw [disorderedTimeIndex_wrap,disorderedPathChart_index,Fin.cons_zero,Fin.succ_last,hlast]
    · rw [disorderedTimeIndex_succ,disorderedPathChart_index]
      have hi : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      rw [hi]; exact Fin.snoc_castSucc _ _ _
  rw [hin,hout]

end TFIMCKG
