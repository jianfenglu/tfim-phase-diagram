module
public import TFIMCKG.DisorderedWorldlinePhysical
/-! A physical nearest-neighbor separator isolates a positive local
worldline factor from the arbitrary complex exterior block. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators Classical

private theorem disorderedRegister_symm_inside {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Finset ι)
    (x : SpinConfig (SpinOutside U)) (a : SpinConfig U) (z : ι) (hz : z∈U) :
    (disorderedMeshRegister U).symm (x,a) z=a ⟨z,hz⟩ := by
  have h := congrArg (fun p : SpinConfig (SpinOutside U) × SpinConfig U => p.2 ⟨z,hz⟩)
    ((disorderedMeshRegister U).apply_symm_apply (x,a))
  exact h

private theorem disorderedRegister_symm_outside {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Finset ι)
    (x : SpinConfig (SpinOutside U)) (a : SpinConfig U) (z : ι) (hz : z∉U) :
    (disorderedMeshRegister U).symm (x,a) z=x ⟨z,hz⟩ := by
  have h := congrArg (fun p : SpinConfig (SpinOutside U) × SpinConfig U => p.1 ⟨z,hz⟩)
    ((disorderedMeshRegister U).apply_symm_apply (x,a))
  exact h

def disorderedTouchedBonds {L : ℕ} (b : Boundary) (W : Finset (Site L)) :
    Finset (Finset (Site L)) :=
  (bonds L b).filter (fun z=>¬Disjoint z W)

def disorderedUntouchedBonds {L : ℕ} (b : Boundary) (W : Finset (Site L)) :
    Finset (Finset (Site L)) :=
  (bonds L b).filter (fun z=>Disjoint z W)

def disorderedExteriorBlock {L : ℕ} (b : Boundary) (U W : Finset (Site L))
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U)) (a : SpinConfig U) :
    SpinCutMatrix (SpinOutside U) :=
  Matrix.diagonal (fun x=>((K*(∑ e ∈ disorderedUntouchedBonds b W,
    ∏ z ∈ e, spin (((disorderedMeshRegister U).symm (x,a)) z)):ℝ):ℂ)) +
    disorderedMeshFlip (SpinOutside U) g - V

def disorderedInteriorWeight {L : ℕ} (b : Boundary) (U W : Finset (Site L))
    (K : ℝ) (a : SpinConfig U) : ℝ :=
  K*(∑ e ∈ disorderedTouchedBonds b W,
    ∏ z ∈ e, spin (((disorderedMeshRegister U).symm (fun _=>false,a)) z))

theorem disorderedExteriorBlock_eq_of_agree_off {L : ℕ} (b : Boundary)
    (U W : Finset (Site L)) (K g : ℝ) (V : SpinCutMatrix (SpinOutside U))
    (a a' : SpinConfig U) (h : ∀ z : U, z.1∉W→a z=a' z) :
    disorderedExteriorBlock b U W K g V a=disorderedExteriorBlock b U W K g V a' := by
  unfold disorderedExteriorBlock
  congr 3
  funext x
  congr 2
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.prod_congr rfl
  intro z hz
  have hW : z∉W := fun hZW => (Finset.disjoint_left.mp ((Finset.mem_filter.mp he).2)) hz hZW
  congr 1
  by_cases hU : z∈U
  · rw [disorderedRegister_symm_inside _ _ _ _ hU,disorderedRegister_symm_inside _ _ _ _ hU]
    exact h ⟨z,hU⟩ hW
  · rw [disorderedRegister_symm_outside _ _ _ _ hU,disorderedRegister_symm_outside _ _ _ _ hU]

theorem disorderedPhysical_diagonal_split {L : ℕ} (b : Boundary) (U W : Finset (Site L))
    (hSep : ∀ e∈disorderedTouchedBonds b W, e⊆U)
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U)) (a : SpinConfig U) :
    disorderedMeshDiagonal b U K g V a =
      ((disorderedInteriorWeight b U W K a : ℝ):ℂ) •
        (1 : SpinCutMatrix (SpinOutside U)) + disorderedExteriorBlock b U W K g V a := by
  unfold disorderedMeshDiagonal disorderedExteriorBlock
  rw [←add_sub_assoc,←add_assoc]
  congr 2
  ext x y
  by_cases hxy : x=y
  · subst y
    simp only [Matrix.diagonal_apply_eq,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one,disorderedInteriorWeight,bondSum,←Complex.ofReal_add,←mul_add]
    congr 2
    rw [←Finset.sum_filter_add_sum_filter_not (s:=bonds L b) (p:=fun e=>Disjoint e W)]
    unfold disorderedUntouchedBonds disorderedTouchedBonds
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.prod_congr rfl
    intro z hz
    have hU := hSep e he hz
    rw [disorderedRegister_symm_inside _ _ _ _ hU,disorderedRegister_symm_inside _ _ _ _ hU]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,hxy]

private theorem disordered_exp_real_shift {B : Type*} [Fintype B] [DecidableEq B]
    (D : Matrix B B ℂ) (r t : ℝ) :
    exp (t • ((r:ℂ) • (1 : Matrix B B ℂ)+D)) =
      ((Real.exp (t*r):ℝ):ℂ) • exp (t • D) := by
  have hsm : t • ((r:ℂ) • (1 : Matrix B B ℂ)) = ((t*r:ℝ):ℂ) • (1 : Matrix B B ℂ) := by
    ext i j
    simp [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  have hComm : Commute (((t*r:ℝ):ℂ) • (1 : Matrix B B ℂ)) (t • D) := by
    rw [←Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  rw [smul_add,hsm,Matrix.exp_add_of_commute _ _ hComm]
  have he : exp (((t*r:ℝ):ℂ) • (1 : Matrix B B ℂ)) =
      ((Real.exp (t*r):ℝ):ℂ) • (1 : Matrix B B ℂ) := by
    let +nondep : NormedAlgebra ℚ (Matrix B B ℂ) := .restrictScalars ℚ ℂ _
    have h := NormedSpace.algebraMap_exp_comm (𝕂:=ℂ) (𝔸:=Matrix B B ℂ) ((t*r:ℝ):ℂ)
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one] at h
    refine h.symm.trans ?_
    rw [←Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]
  rw [he,Matrix.smul_mul,one_mul]

theorem disorderedPhysical_path_positive_factor {L M : ℕ} (b : Boundary)
    (U W : Finset (Site L)) (hSep : ∀ e∈disorderedTouchedBonds b W, e⊆U)
    (K g t : ℝ) (V : SpinCutMatrix (SpinOutside U)) (w : Fin (M+1)→SpinConfig U) :
    disorderedMeshExteriorWeight (fun a=>exp (t • disorderedMeshDiagonal b U K g V a)) w =
      ((∏ j, Real.exp (t*disorderedInteriorWeight b U W K (w j)):ℝ):ℂ) *
      disorderedMeshExteriorWeight
        (fun a=>exp (t • disorderedExteriorBlock b U W K g V a)) w := by
  simp_rw [disorderedPhysical_diagonal_split b U W hSep K g V,disordered_exp_real_shift]
  rw [disorderedMeshExterior_scalar,Complex.ofReal_prod]

end TFIMCKG
