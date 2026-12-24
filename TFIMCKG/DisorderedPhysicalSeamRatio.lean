module
public import TFIMCKG.DisorderedSeamRatio
public import TFIMCKG.DisorderedSameMeshVariation
/-! Exact observation-block quantitative bounds for physical Trotter
slices in their original diagonal/transverse order. A bounded local
diagonal energy and a transfer at field g give the mesh-independent
bound exp(2 energy+g times number of observed sites). -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

variable {B : Type*} [Fintype B] [DecidableEq B]

theorem disorderedTransverse_rowsum (δ : ℝ) (a : SpinConfig B) :
    (∑ v : SpinConfig B,∏ x : B,transverseKernelFactor δ (a x) (v x)) =
      Real.exp (δ*(Fintype.card B:ℝ)) := by
  have hh (x : B) : (∑ b : Bool,transverseKernelFactor δ (a x) b) = Real.exp δ := by
    cases a x <;> simp [transverseKernelFactor,Real.cosh_eq,Real.sinh_eq] <;> ring
  rw [mul_comm δ,Real.exp_nat_mul]
  simpa only [Fintype.piFinset_univ,hh,Finset.prod_const,Finset.card_univ] using
    (Finset.sum_prod_piFinset (Finset.univ : Finset Bool) (fun x : B=>transverseKernelFactor δ (a x)))

def disorderedPhysicalObservationTransfer (g t : ℝ) (E : SpinConfig B→ℝ) :
    SpinCutMatrix B :=
  Matrix.diagonal (fun a=>(Real.exp (t*E a):ℂ)) * exp (t • disorderedMeshFlip B g)

theorem disorderedPhysicalObservation_ratio (M : ℕ) (g C : ℝ) (hg : 0≤g)
    (E : Fin (M+1)→SpinConfig B→ℝ) (hE : ∀ j a,|E j a|≤C)
    (O : SpinCutMatrix B) (hO : ∀ i j,‖O i j‖≤1) :
    let t : ℝ := ((M:ℝ)+1)⁻¹
    let F := ((List.finRange (M+1)).map (fun j=>disorderedPhysicalObservationTransfer g t (E j))).prod
    F.trace≠0 ∧ ‖(O*F).trace/F.trace‖≤Real.exp (2*C+g*(Fintype.card B:ℝ)) := by
  intro t F
  let Q (j : Fin (M+1)) : Matrix (SpinConfig B) (SpinConfig B) ℝ :=
    fun a b=>Real.exp (t*E j a)*∏ x,transverseKernelFactor (t*g) (a x) (b x)
  have ht : 0≤t := by dsimp [t]; positivity
  have hSpan (j : Fin (M+1)) :
      disorderedPhysicalObservationTransfer g t (E j)=(Q j).map Complex.ofReal := by
    ext a b
    unfold disorderedPhysicalObservationTransfer
    rw [Matrix.diagonal_mul,disorderedSameMesh_transverse_entry]
    change (Real.exp (t*E j a):ℂ)*(↑(∏ x,transverseKernelFactor (t*g) (a x) (b x)):ℂ)=((Q j a b:ℝ):ℂ)
    dsimp only [Q]
    rw [Complex.ofReal_mul]
  have hPos (j : Fin (M+1)) (a b : SpinConfig B) : 0≤Q j a b := by
    apply mul_nonneg (Real.exp_pos _).le
    apply Finset.prod_nonneg
    intro x _
    unfold transverseKernelFactor
    split
    · exact (Real.cosh_pos _).le
    · exact Real.sinh_nonneg_iff.mpr (mul_nonneg ht hg)
  have hRow (j : Fin (M+1)) (a : SpinConfig B) :
      (∑ b,Q j a b)≤Real.exp (t*(C+g*(Fintype.card B:ℝ))) := by
    unfold Q
    rw [←Finset.mul_sum,disorderedTransverse_rowsum,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp (hE j a)).2 ht
    nlinarith only [hh]
  have hDiag (j : Fin (M+1)) (a : SpinConfig B) :
      Real.exp (t*(-C))≤Q j a a := by
    unfold Q transverseKernelFactor
    simp only [ite_true]
    have hExp : Real.exp (t*(-C))≤Real.exp (t*E j a) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hE j a)).1 ht)
    exact hExp.trans (le_mul_of_one_le_right (Real.exp_pos _).le
      (Finset.one_le_prod₀ (fun _ _=>Real.one_le_cosh _)))
  have h := disorderedSeamReadout_ratio M Q O _ _ (Real.exp_pos _) (Real.exp_pos _).le hPos hRow hDiag hO
  change (((List.finRange (M+1)).map (fun j=>(Q j).map Complex.ofReal)).prod).trace≠0 ∧
    ‖(O*((List.finRange (M+1)).map (fun j=>(Q j).map Complex.ofReal)).prod).trace/
      (((List.finRange (M+1)).map (fun j=>(Q j).map Complex.ofReal)).prod).trace‖≤_ at h
  simp_rw [←hSpan] at h
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [←Real.exp_sub,←Real.exp_nat_mul]
  apply congrArg Real.exp
  have hdt : ((M+1:ℕ):ℝ)*t=1 := by dsimp [t]; push_cast; field_simp
  rw [show t*(C+g*(Fintype.card B:ℝ))-t*(-C)=t*(2*C+g*(Fintype.card B:ℝ)) by ring,←mul_assoc,hdt,one_mul]

end TFIMCKG
