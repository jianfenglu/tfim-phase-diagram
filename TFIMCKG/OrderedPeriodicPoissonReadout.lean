module
public import TFIMCKG.OrderedPeriodicPoissonMeshLaw
public import Mathlib.MeasureTheory.Integral.Pi

/-! Actual independent-count expectations and the deterministic
closed-readout event. At a mesh boundary the readout uses marks in
[0,t), so no ambiguity remains even before discarding boundary marks. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators NNReal

/-- The last cell is the wrap cell. Its successor in the closed word
is the initial spin; all other cells use their ordinary successor. -/
theorem orderedCycle_snoc_succ (M : ℕ) (a : Fin (M+1)→Bool) (i : Fin (M+1)) :
    Fin.snoc (α := fun _=>Bool) a (a 0) i.succ = a (i+1) := by
  by_cases h : i.val+1 < M+1
  · let j : Fin (M+1) := ⟨i.val+1,h⟩
    have hj : j.castSucc=i.succ := by apply Fin.ext; rfl
    have hj' : j=i+1 := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one']
      have H : 1 < M+1 := by omega
      rw [Nat.mod_eq_of_lt H, Nat.mod_eq_of_lt h]
    rw [← hj,Fin.snoc_castSucc,hj']
  · have hi : i.val=M := by omega
    have hl : i.succ=Fin.last (M+1) := by apply Fin.ext; simp [hi]
    have hnext : i+1=0 := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one',Fin.val_zero]
      cases M with
      | zero => simp [hi]
      | succ M =>
        rw [hi, Nat.mod_eq_of_lt (by omega : 1 < M+1+1), Nat.mod_self]
    rw [hl,Fin.snoc_last,hnext]

/-- A closed word with fixed initial sign is forced by its adjacent
cell flip indicators. An open traversal can be used up to and including
its terminal time, with the latter identifying the closure event. -/
theorem orderedPeriodicPoisson_readout_iff (M : ℕ) (a : Fin (M+1)→Bool)
    (b : Fin (M+2)→Bool) (n : Fin (M+1)→ℕ)
    (step : ∀ i, n i % 2 = (if b i.castSucc=b i.succ then 0 else 1)) :
    b=Fin.snoc (α:=fun _=>Bool) a (a 0) ↔
      b 0=a 0 ∧ ∀ i, n i % 2 = (if a i=a (i+1) then 0 else 1) := by
  constructor
  · rintro rfl
    constructor
    · change Fin.snoc (α:=fun _=>Bool) a (a 0) ((0:Fin (M+1)).castSucc)=a 0
      rw [Fin.snoc_castSucc]
    · intro i
      simpa only [Fin.snoc_castSucc,orderedCycle_snoc_succ] using step i
  · rintro ⟨h0,h⟩
    funext j
    induction j using Fin.induction with
    | zero =>
      change b 0=Fin.snoc (α:=fun _=>Bool) a (a 0) ((0:Fin (M+1)).castSucc)
      simpa only [Fin.snoc_castSucc] using h0
    | succ i ih =>
      rw [orderedCycle_snoc_succ]
      have hleft : b i.castSucc=a i := by simpa only [Fin.snoc_castSucc] using ih
      have hs := (step i).symm.trans (h i)
      rw [hleft] at hs
      cases ha : a i <;> cases hb : b i.succ <;> cases hc : a (i+1) <;> simp_all

/-- Independence of all Poisson cell counts yields the factorization
for the exact required parity cylinder of a prescribed word. This can
be applied directly to `markedPoissonCircle_counts_hasLaw`, using
`r * p x = g` at every site. -/
theorem orderedPeriodicPoisson_cellProduct (M : ℕ) {V : Type*} [Fintype V]
    (r : ℝ≥0) (a : SpinConfig (GraphFKVertex V M)) :
    (∫ n : GraphFKVertex V M→ℕ,
      (∏ z : GraphFKVertex V M,
        if n z % 2 = (if a z=a (z.1,z.2+1) then 0 else 1) then (1:ℝ) else 0)
      ∂(Measure.pi (fun _ : GraphFKVertex V M=>poissonMeasure r))) =
      ∏ z : GraphFKVertex V M, orderedPoissonParityValue r (a z) (a (z.1,z.2+1)) := by
  exact integral_fintype_prod_eq_prod (μ := fun _ : GraphFKVertex V M => poissonMeasure r)
    (fun (z : GraphFKVertex V M) (n : ℕ) =>
      if n % 2 = (if a z=a (z.1,z.2+1) then 0 else 1) then (1:ℝ) else 0)

end TFIMCKG
