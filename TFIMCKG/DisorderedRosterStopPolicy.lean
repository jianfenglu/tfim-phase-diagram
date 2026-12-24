module
public import TFIMCKG.DisorderedRosterSpatial
public import TFIMCKG.DisorderedStoppingRule
/-! The implemented clock policy stops at the first small actual
dependence set in the latter half of the breadth-first generations,
or at the final checkpoint. This ties the late-history stopping
criterion to the realized tape rather than an independent event. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def disorderedUnstoppedRun {S : Type*} (next : ℕ→S→Bool→S)
    (start : S) (coin : ℕ→Bool) : ℕ→S
  | 0 => start
  | t+1 => next t (disorderedUnstoppedRun next start coin t) (coin t)

theorem disorderedExecuteStop_at_first {S : Type*}
    (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool) (coin : ℕ→Bool)
    (run : ℕ→S) (hRun : ∀ t,run (t+1)=next t (run t) (coin t))
    (n t h : ℕ) (hh : h≤n)
    (hEarly : ∀ i<h,stop (t+i) (run (t+i))=false)
    (hStop : h=n ∨ stop (t+h) (run (t+h))=true) :
    disorderedExecuteStop next stop n t (run t) (fun i=>coin (t+i.val))=(t+h,run (t+h)) := by
  induction n generalizing t h with
  | zero =>
    have he : h=0 := Nat.eq_zero_of_le_zero hh
    subst h
    simp [disorderedExecuteStop]
  | succ n ih =>
    cases h with
    | zero =>
      have hs : stop t (run t)=true := by
        simpa using hStop.resolve_left (by omega)
      simp [disorderedExecuteStop,hs]
    | succ h =>
      have hs : stop t (run t)=false := by simpa using hEarly 0 (Nat.zero_lt_succ _)
      simp only [disorderedExecuteStop,hs,Bool.false_eq_true,ite_false,Fin.val_zero,add_zero,←hRun]
      have hTail : Fin.tail (fun i : Fin (n+1)=>coin (t+i.val)) =
          (fun i : Fin n=>coin (t+1+i.val)) := by
        funext i
        change coin (t+i.succ.val)=coin (t+1+i.val)
        congr 1
        simp
        omega
      rw [hTail]
      have hEq : t+(h+1)=t+1+h := by omega
      rw [hEq]
      apply ih (t+1) h (Nat.le_of_succ_le_succ hh)
      · intro i hi
        have h := hEarly (i+1) (by omega)
        simpa only [show t+(i+1)=t+1+i by omega] using h
      · rcases hStop with hEq'|hS
        · exact Or.inl (Nat.succ.inj hEq')
        · exact Or.inr (by simpa only [hEq] using hS)

theorem disorderedStoppingGeneration_first (n : ℕ) (ε : ℝ) (material : ℕ→ℕ)
    (j : ℕ) (hj : (n+1)/2≤j) (hjn : j≤n)
    (h : ((material j:ℝ)≤ε*(n:ℝ)) ∨ j=n) :
    disorderedStoppingGeneration n ε material≤j := by
  unfold disorderedStoppingGeneration
  exact Nat.find_min' _ ⟨hj,hjn,h⟩

def disorderedClockStop {S : Type*} (stage : ℕ→ℕ) (n : ℕ) (ε : ℝ) (size : S→ℕ)
    (j : ℕ) (s : S) : Bool :=
  decide (∃ l,(n+1)/2≤l ∧ l≤n ∧ stage l=j ∧ ((size s:ℝ)≤ε*(n:ℝ) ∨ l=n))

theorem disorderedClockStop_at_stage {S : Type*}
    (next : ℕ→S→Bool→S) (initial : S) (coin : ℕ→Bool)
    (stage : ℕ→ℕ) (n N : ℕ) (ε : ℝ) (size : S→ℕ)
    (hStage : StrictMonoOn stage (Set.Iic n)) (hFinal : stage n=N) :
    let run := disorderedUnstoppedRun next initial coin
    let g := disorderedStoppingGeneration n ε (fun j=>size (run (stage j)))
    disorderedExecuteStop next (disorderedClockStop stage n ε size) N 0 initial (fun i=>coin i.val)=
      (stage g,run (stage g)) := by
  intro run g
  obtain ⟨hLow,hHigh,hSmall⟩ := disorderedStoppingGeneration_mem n ε (fun j=>size (run (stage j)))
  have hMon : MonotoneOn stage (Set.Iic n) := hStage.monotoneOn
  have hG : stage g≤N := by rw [←hFinal];exact hMon hHigh (Set.mem_Iic.mpr le_rfl) hHigh
  have hs : disorderedClockStop stage n ε size (stage g) (run (stage g))=true := by
    unfold disorderedClockStop
    exact decide_eq_true ⟨g,hLow,hHigh,rfl,hSmall⟩
  have hBefore (i : ℕ) (hi : i<stage g) :
      disorderedClockStop stage n ε size i (run i)=false := by
    unfold disorderedClockStop
    apply decide_eq_false
    rintro ⟨j,hL,hN,hClock,hSize⟩
    have hPrev : j<g := by
      by_contra! hh
      have hd : stage g≤stage j := hMon hHigh hN hh
      omega
    have hS := disorderedStoppingGeneration_first n ε (fun j=>size (run (stage j))) j hL hN
      (by simpa [hClock] using hSize)
    omega
  simpa only [show run 0=initial from rfl,zero_add] using
    disorderedExecuteStop_at_first next (disorderedClockStop stage n ε size) coin run
      (fun i=>rfl) N 0 (stage g) hG
      (fun i hi=>by simpa using hBefore i hi) (Or.inr (by simpa using hs))

end TFIMCKG
