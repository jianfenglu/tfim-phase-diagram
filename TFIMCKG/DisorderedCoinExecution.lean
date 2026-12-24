module
public import TFIMCKG.DisorderedResamplingCoinTape
public import TFIMCKG.DisorderedAdaptiveStopping
/-! Independent complete tape execution of finite adaptive stopping.
Unused coins after an early stop sum to one. Consequently the
optional-stopping identity is a literal sum over full coin tapes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def disorderedLinearTapeWeight (p : ℝ) {n : ℕ} (w : Fin n→Bool) : ℝ :=
  ∏ i,disorderedCoinWeight p (w i)

theorem disorderedLinearTapeWeight_sum (p : ℝ) (n : ℕ) :
    (∑ w : Fin n→Bool,disorderedLinearTapeWeight p w)=1 := by
  have hs : (∑ w : Bool,disorderedCoinWeight p w)=1 := by
    rw [Fintype.sum_bool]
    simp [disorderedCoinWeight]
  unfold disorderedLinearTapeWeight
  exact (disordered_finiteProduct_sum (fun (_:Fin n)=>disorderedCoinWeight p)).trans (by simp only [hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_pow])

def disorderedExecuteStop {S : Type*} (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool) :
    (n t : ℕ)→S→(Fin n→Bool)→ℕ×S
  | 0,t,s,_ => (t,s)
  | n+1,t,s,w => if stop t s then (t,s) else
      disorderedExecuteStop next stop n (t+1) (next t s (w 0)) (Fin.tail w)

theorem disorderedStoppedMean_eq_tape {S : Type*} (p : ℝ) (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool)
    (out : ℕ→S→ℝ) (n t : ℕ) (s : S) :
    disorderedStoppedMean p next stop out n t s =
      ∑ w : Fin n→Bool,disorderedLinearTapeWeight p w *
        out (disorderedExecuteStop next stop n t s w).1 (disorderedExecuteStop next stop n t s w).2 := by
  induction n generalizing t s with
  | zero =>
    simp [disorderedStoppedMean,disorderedExecuteStop,disorderedLinearTapeWeight]
  | succ n ih =>
    by_cases hs : stop t s=true
    · simp_rw [disorderedStoppedMean,disorderedExecuteStop,hs,ite_true,←Finset.sum_mul,
        disorderedLinearTapeWeight_sum,one_mul]
    · have hfalse : stop t s=false := by cases h : stop t s <;> simp_all
      simp only [disorderedStoppedMean,disorderedExecuteStop,hfalse,Bool.false_eq_true,ite_false]
      let e : Bool×(Fin n→Bool)≃(Fin (n+1)→Bool) := Fin.consEquiv (fun _=>Bool)
      rw [←Fintype.sum_equiv e (fun w=>(disorderedCoinWeight p w.1*disorderedLinearTapeWeight p w.2)*
        out (disorderedExecuteStop next stop n (t+1) (next t s w.1) w.2).1
            (disorderedExecuteStop next stop n (t+1) (next t s w.1) w.2).2)
        _ (fun w=>by
          have hTail : Fin.tail (e w)=w.2 := by funext i; rfl
          have hZero : e w 0=w.1 := rfl
          have hWeight : disorderedLinearTapeWeight p (e w)=disorderedCoinWeight p w.1*
              disorderedLinearTapeWeight p w.2 := by simp [e,disorderedLinearTapeWeight,Fin.prod_univ_succ]
          rw [hTail,hZero,hWeight]),
        Fintype.sum_prod_type,Fintype.sum_bool]
      simp_rw [mul_assoc,←Finset.mul_sum,←ih]
      simp [disorderedCoinWeight,add_comm]

end TFIMCKG
