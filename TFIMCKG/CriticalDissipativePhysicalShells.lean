module
public import TFIMCKG.CriticalDissipativeNestedShells
public import TFIMCKG.CriticalDissipativeIntegratedSupport
public import TFIMCKG.CriticalDissipativePairedContraction

/-! For a finite family of nested physical jump cuts the complement of
each influence is exactly an honest truncated CKG auxiliary generator,
not an arbitrary sum of the signed shell differences. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter NormedSpace
open scoped Classical CStarAlgebra BigOperators Matrix Matrix.Norms.L2Operator

variable {s c I : Type*} [Fintype s] [DecidableEq s] [Fintype c] [MeasurableSpace I]

abbrev CriticalPhysicalGen (s : Type*) [Fintype s] :=
  CriticalPairedOp s→L[ℂ]CriticalPairedOp s

def criticalPhysicalCutGen (μ : c→Measure I)
    (J : c→ℕ→I→SpinCutMatrix (s×Bool)) (x : c) (r : ℕ) :
    CriticalPhysicalGen s :=
  ∫ i,criticalAuxDarkJump (exteriorLRPairedMap s (J x r i)) ∂μ x

omit [Fintype c] in
theorem criticalPhysicalCutGen_zero
    (μ : c→Measure I) (J : c→ℕ→I→SpinCutMatrix (s×Bool))
    (h₀ : ∀ x i,J x 0 i=0) (x : c) : criticalPhysicalCutGen μ J x 0=0 := by
  have hZero : criticalAuxDarkJump (0:CriticalPairedOp s)=0 := by
    ext A : 1
    simp [criticalAuxDarkJump_apply]
  simp [criticalPhysicalCutGen,h₀,hZero]

def criticalPhysicalShell (μ : c→Measure I)
    (J : c→ℕ→I→SpinCutMatrix (s×Bool)) (N : ℕ) (a : c×Fin N) :
    CriticalPhysicalGen s :=
  criticalPhysicalCutGen μ J a.1 (a.2.val+1)-criticalPhysicalCutGen μ J a.1 a.2.val

def criticalPhysicalComplement (μ : c→Measure I)
    (J : c→ℕ→I→SpinCutMatrix (s×Bool)) (N : ℕ)
    (Z : c→ℕ→Finset s) (X : Finset s) : CriticalPhysicalGen s :=
  ∑ a∈(Finset.univ.filter fun a : c×Fin N=>Disjoint X (Z a.1 a.2.val)),
    criticalPhysicalShell μ J N a

theorem criticalPhysicalComplement_eq
    (μ : c→Measure I) (J : c→ℕ→I→SpinCutMatrix (s×Bool)) (N : ℕ)
    (Z : c→ℕ→Finset s) (hZ : ∀ x,Monotone (Z x))
    (X : Finset s) (h₀ : ∀ x i,J x 0 i=0) :
    ∃ m : c→ℕ,(∀ x,m x≤N) ∧
      criticalPhysicalComplement μ J N Z X=∑ x,criticalPhysicalCutGen μ J x (m x) := by
  obtain ⟨m,hm,he⟩ := criticalDisjointNestedShells_telescope_centers
    (Finset.univ : Finset c) Z hZ X (fun _=>N) (criticalPhysicalCutGen μ J)
    (criticalPhysicalCutGen_zero μ J h₀)
  refine ⟨m,hm,?_⟩
  rw [←he]
  unfold criticalPhysicalComplement
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_filter]
  let f (r : ℕ) : CriticalPhysicalGen s := if Disjoint X (Z x r) then
    criticalPhysicalCutGen μ J x (r+1)-criticalPhysicalCutGen μ J x r else 0
  calc
    _ = ∑ r : Fin N,f r.val := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : Disjoint X (Z x r.val) <;>
        simp only [f,criticalPhysicalShell,h,ite_true,ite_false]
    _ = ∑ r∈Finset.range N,f r := Fin.sum_univ_eq_sum_range f N
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : Disjoint X (Z x r) <;> simp only [f,h,ite_true,ite_false]

theorem criticalPhysicalComplement_norm_le_one
    (μ : c→Measure I) (J : c→ℕ→I→SpinCutMatrix (s×Bool)) (N : ℕ)
    (Z : c→ℕ→Finset s) (hZ : ∀ x,Monotone (Z x))
    (X : Finset s) (h₀ : ∀ x i,J x 0 i=0)
    (hJ : ∀ x r,Integrable (fun i=>criticalDissipativeMatrixJump (J x r i)) (μ x))
    (hG : ∀ x r,Integrable (fun i=>criticalDissipativeMatrixConj (J x r i)) (μ x))
    (hK : ∀ x r,Integrable (fun i=>(J x r i)ᴴ*J x r i) (μ x))
    (t : ℝ) (ht : 0≤t) :
    ‖criticalDissipativeEndExp (t•criticalPhysicalComplement μ J N Z X)‖≤1 := by
  obtain ⟨m,_,he⟩ := criticalPhysicalComplement_eq μ J N Z hZ X h₀
  rw [he]
  exact criticalDissipativePairedSumIntegralExp_norm_le_one Finset.univ μ
    (fun x=>J x (m x)) (fun x=>hJ x (m x)) (fun x=>hG x (m x))
    (fun x=>hK x (m x)) t ht

theorem criticalPhysicalShell_sum_eq
    (μ : c→Measure I) (J : c→ℕ→I→SpinCutMatrix (s×Bool)) (N : ℕ)
    (h₀ : ∀ x i,J x 0 i=0) :
    (∑ a : c×Fin N,criticalPhysicalShell μ J N a) =
      ∑ x,criticalPhysicalCutGen μ J x N := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have he (k : ℕ) : (∑ r∈Finset.range k,
      (criticalPhysicalCutGen μ J x (r+1)-criticalPhysicalCutGen μ J x r)) =
      criticalPhysicalCutGen μ J x k-criticalPhysicalCutGen μ J x 0 := by
    induction k with
    | zero => rw [Finset.range_zero,Finset.sum_empty]; abel
    | succ k ih => rw [Finset.sum_range_succ,ih]; abel
  change (∑ r : Fin N,(criticalPhysicalCutGen μ J x (r.val+1)-
    criticalPhysicalCutGen μ J x r.val))=_
  rw [Fin.sum_univ_eq_sum_range (fun r=>criticalPhysicalCutGen μ J x (r+1)-
    criticalPhysicalCutGen μ J x r) N,he,criticalPhysicalCutGen_zero μ J h₀]
  abel

end TFIMCKG
