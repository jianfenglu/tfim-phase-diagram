module
public import TFIMCKG.CriticalDissipativePhysicalInfluenceCore
public import TFIMCKG.CriticalDissipativeWrappedInfluence

/-! Real doubled-space propagation, valid for the finite shell
decomposition of any bounded rounded-off quantum generator. The
weighted eye of the estimate is the genuine local error row. Neither
the proof nor the bound uses the norm of its full generator. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter NormedSpace
open scoped Classical CStarAlgebra BigOperators Matrix Matrix.Norms.L2Operator
variable {s c I : Type*} [Fintype s] [DecidableEq s] [Fintype c] [MeasurableSpace I]

set_option maxHeartbeats 850000 in
theorem criticalPhysicalDissipativeInfluence
    (μ : c→Measure I) (J : c→ℕ→I→SpinCutMatrix (s×Bool)) (N : ℕ)
    (Z : c→ℕ→Finset s) (hZ : ∀ x,Monotone (Z x))
    (hZn : ∀ x r,(Z x r).Nonempty)
    (h₀ : ∀ x i,J x 0 i=0)
    (hJ : ∀ x r,Integrable (fun i=>criticalDissipativeMatrixJump (J x r i)) (μ x))
    (hG : ∀ x r,Integrable (fun i=>criticalDissipativeMatrixConj (J x r i)) (μ x))
    (hK : ∀ x r,Integrable (fun i=>(J x r i)ᴴ*J x r i) (μ x))
    (hSupport : ∀ x r,∀ᵐ i ∂μ x, ∀ k∈({r,r+1}:Finset ℕ),
      exteriorDoubledLocalCLM (Z x r:Set s) (exteriorLRPairedMap s (J x k i)) ∧
      exteriorDoubledLocalCLM (Z x r:Set s) (star (exteriorLRPairedMap s (J x k i))))
    (dist : s→ℝ) (μs κ : ℝ) (hμ : 0≤μs) (hκ : 0≤κ)
    (d : c×Fin N→ℝ)
    (hD : ∀ a x,x∈Z a.1 a.2.val → ∀y∈Z a.1 a.2.val,dist x-dist y≤d a)
    (hRows : ∀ x,∑ a : c×Fin N,(if x∈Z a.1 a.2.val then
      (2*‖criticalPhysicalShell μ J N a‖)*((Z a.1 a.2.val).card:ℝ)*Real.exp (μs*d a) else 0)≤κ)
    (X Y : Finset s) (hX : X.Nonempty) (hY : ∀x∈Y,dist x=0)
    (B : CriticalPairedOp s) (hB : exteriorDoubledLocalCLM (Y:Set s) B)
    (t : ℝ) (ht : 0≤t) :
    ‖criticalPauliPairedInfluence X
      (criticalDissipativeEndExp (t•∑ x,criticalPhysicalCutGen μ J x N) B)‖≤
      (2*‖B‖)*criticalDissipativeWeight dist μs X*Real.exp (κ*t) := by
  let A := c×Fin N
  let P : Option A→Finset s := fun a=>a.elim X (fun a=>Z a.1 a.2.val)
  let Δ : A → (CriticalPairedOp s→L[ℂ]CriticalPairedOp s) := criticalPhysicalShell μ J N
  let M : Option A → (CriticalPairedOp s→L[ℂ]CriticalPairedOp s) := criticalPauliPairedInfluence ∘ P
  let R : Option A → (CriticalPairedOp s→L[ℂ]CriticalPairedOp s) := criticalPhysicalComplement μ J N Z ∘ P
  let D : (CriticalPairedOp s→L[ℂ]CriticalPairedOp s) := ∑ x,criticalPhysicalCutGen μ J x N
  have hInt (x : c) (r : ℕ) :
      Integrable (fun i=>criticalAuxDarkJump (exteriorLRPairedMap s (J x r i))) (μ x) :=
    criticalPhysicalCutGen_integrable _ _ (hJ x r)
  have hFac (a : A) : Δ a*M (some a)=Δ a :=
    criticalPhysicalShell_factor μ J N a (Z a.1 a.2.val) (hJ a.1) (hSupport a.1 a.2.val)
  have hComm (i : Option A) : Commute (M i) (R i) :=
    criticalPhysicalComplement_commute μ J N Z (P i) hInt hSupport
  have hC (i : Option A) (u : ℝ) (hu : 0≤u) : ‖criticalDissipativeEndExp (u•R i)‖≤1 :=
    criticalPhysicalComplement_norm_le_one μ J N Z hZ (P i) h₀ hJ hG hK u hu
  have hSplit (i : Option A) :
      D-R i=∑ a∈(Finset.univ.filter fun a=>¬Disjoint (P i) (P (some a))),Δ a := by
    have he := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset A)
      (fun a=>Disjoint (P i) (Z a.1 a.2.val)) Δ
    rw [show (∑ a : A,Δ a)=D from criticalPhysicalShell_sum_eq μ J N h₀] at he
    rw [←he]
    change (R i+_)-R i=_
    abel
  have hn (i : Option A) : (P i).Nonempty := by
    cases i with
    | none => exact hX
    | some a => exact hZn a.1 a.2.val
  have hRows' (x : s) :
      (∑ j : A, @ite ℝ (x∈P (some j))
        (@Finset.decidableMem s (fun a b=>Classical.propDecidable (a=b)) x (P (some j)))
        ((2*‖Δ j‖)*((P (some j)).card:ℝ)*Real.exp (μs*d j)) 0)≤κ := by
    refine le_trans ?_ (hRows x)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x∈Z j.1 j.2.val <;> simp only [P,Option.elim,Δ,hj,ite_true,ite_false]
  have hInit (i : Option A) (hd : Disjoint (P i) Y) : M i B=0 :=
    criticalPauliPairedInfluence_zero_disjoint (P i) (Finset.disjoint_coe.mpr hd) B hB
  have hM (i : Option A) : ‖M i‖≤2 := criticalPauliPairedInfluence_norm_le_two (P i)
  change ‖M none (criticalDissipativeEndExp (t•D) B)‖≤_
  refine criticalDissipativeInfluence_wrapped
    (E:=CriticalPairedOp s) (ι:=Option A) (α:=A) (V:=s)
    D M R Δ some P hn dist μs κ hμ hκ d hD hRows'
    B Y hY hInit hM hComm hC ?_ hFac none t ht
  intro i
  refine (hSplit i).trans ?_
  apply congrArg (fun T : Finset A=>∑ j∈T,Δ j)
  ext j
  simp only [Finset.mem_filter]

end TFIMCKG
