module
public import TFIMCKG.CriticalDissipativePhysicalShells

/-! Real doubled-space propagation, valid for the finite shell
decomposition of any bounded rounded-off quantum generator. The
weighted eye of the estimate is the genuine local error row. Neither
the proof nor the bound uses the norm of its full generator. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter NormedSpace
open scoped Classical CStarAlgebra BigOperators Matrix Matrix.Norms.L2Operator
variable {s c I : Type*} [Fintype s] [DecidableEq s] [Fintype c] [MeasurableSpace I]

omit [Fintype c] in
theorem criticalPhysicalCutGen_integrable
    (μ : Measure I) (J : I→SpinCutMatrix (s×Bool))
    (hJ : Integrable (fun i=>criticalDissipativeMatrixJump (J i)) μ) :
    Integrable (fun i=>criticalAuxDarkJump (exteriorLRPairedMap s (J i))) μ := by
  let C := criticalDissipativePairedConjugationCLM s
  have hi := ContinuousLinearMap.integrable_comp (𝕜:=ℂ) (𝕜':=ℂ) (σ:=RingHom.id ℂ)
    (H:=CriticalMatrixEnd (SpinConfig (s×Bool))) (E:=(CriticalPairedOp s→L[ℂ]CriticalPairedOp s))
    C hJ
  exact hi.congr (ae_of_all _ fun i=>criticalDissipativePairedConjugation_jump (J i))

omit [Fintype c] in
theorem criticalPhysicalShell_factor
    (μ : c→Measure I) (J : c→ℕ→I→SpinCutMatrix (s×Bool)) (N : ℕ)
    (a : c×Fin N) (Z : Finset s)
    (hJ : ∀ k,Integrable (fun i=>criticalDissipativeMatrixJump (J a.1 k i)) (μ a.1))
    (hSup : ∀ᵐ i ∂μ a.1, ∀ k∈({a.2.val,a.2.val+1}:Finset ℕ),
      exteriorDoubledLocalCLM (Z:Set s) (exteriorLRPairedMap s (J a.1 k i)) ∧
      exteriorDoubledLocalCLM (Z:Set s) (star (exteriorLRPairedMap s (J a.1 k i)))) :
    criticalPhysicalShell μ J N a * criticalPauliPairedInfluence Z=
      criticalPhysicalShell μ J N a := by
  apply criticalPauliPairedIntegratedShell_influence_factor (μ a.1) Z
    (fun i=>exteriorLRPairedMap s (J a.1 (a.2.val+1) i))
    (fun i=>exteriorLRPairedMap s (J a.1 a.2.val i))
    (criticalPhysicalCutGen_integrable _ _ (hJ _))
    (criticalPhysicalCutGen_integrable _ _ (hJ _))
  · exact hSup.mono fun i hi=>hi _ (by simp)
  · exact hSup.mono fun i hi=>hi _ (by simp)

set_option maxHeartbeats 450000 in
theorem criticalPhysicalComplement_commute
    (μ : c→Measure I) (J : c→ℕ→I→SpinCutMatrix (s×Bool)) (N : ℕ)
    (Z : c→ℕ→Finset s) (X : Finset s)
    (hI : ∀ x k,Integrable (fun j=>criticalAuxDarkJump (exteriorLRPairedMap s (J x k j))) (μ x))
    (hS : ∀ x r,∀ᵐ j ∂μ x, ∀ k∈({r,r+1}:Finset ℕ),
      exteriorDoubledLocalCLM (Z x r:Set s) (exteriorLRPairedMap s (J x k j)) ∧
      exteriorDoubledLocalCLM (Z x r:Set s) (star (exteriorLRPairedMap s (J x k j)))) :
    Commute (criticalPauliPairedInfluence X) (criticalPhysicalComplement μ J N Z X) := by
  let M := criticalPauliPairedInfluence X
  let Δ := criticalPhysicalShell μ J N
  let S := Finset.univ.filter fun a : c×Fin N=>Disjoint X (Z a.1 a.2.val)
  have hCenter (a : c×Fin N) (ha : a∈S) (k : ℕ) (hk : k∈({a.2.val,a.2.val+1}:Finset ℕ)) :
      Commute M (criticalPhysicalCutGen μ J a.1 k) := by
    have hd : Disjoint (X : Set s) (Z a.1 a.2.val:Set s) :=
      Finset.disjoint_coe.mpr (Finset.mem_filter.mp ha).2
    exact criticalPauliPairedIntegratedDarkJump_disjoint_influence_commute
      (μ a.1) X hd (fun j=>exteriorLRPairedMap s (J a.1 k j))
      (hI a.1 k) ((hS a.1 a.2.val).mono fun _ hj=>hj k hk)
  have hStep (a : c×Fin N) (ha : a∈S) (B' : CriticalPairedOp s) :
      M (Δ a B')=Δ a (M B') := by
    have ha₁ := DFunLike.congr_fun (hCenter a ha (a.2.val+1) (by simp)).eq B'
    have ha₀ := DFunLike.congr_fun (hCenter a ha a.2.val (by simp)).eq B'
    change M (criticalPhysicalCutGen μ J a.1 (a.2.val+1) B')=
       criticalPhysicalCutGen μ J a.1 (a.2.val+1) (M B') at ha₁
    change M (criticalPhysicalCutGen μ J a.1 a.2.val B')=
       criticalPhysicalCutGen μ J a.1 a.2.val (M B') at ha₀
    simp only [Δ,criticalPhysicalShell,sub_apply,map_sub,ha₁,ha₀]
  change M*(∑ a∈S,Δ a)=(∑ a∈S,Δ a)*M
  apply ContinuousLinearMap.ext
  intro B'
  change M ((∑ a∈S,Δ a) B')=(∑ a∈S,Δ a) (M B')
  simp only [sum_apply,map_sum]
  exact Finset.sum_congr rfl fun a ha=>hStep a ha B'

end TFIMCKG
