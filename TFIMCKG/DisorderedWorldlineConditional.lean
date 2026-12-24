module
public import TFIMCKG.DisorderedWorldlineInterior
/-! The exact positive conditional kernel of the real finite-mesh TFIM
inside a separated region. The same normalized conditional identity
holds with any exterior quantum matrix, including complex path weights. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator Topology

section
variable {s : Type*} [Fintype s] [DecidableEq s]

def disorderedPathJoin (P : Finset s) {M : ℕ}
    (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
    Fin (M+1)→SpinConfig s :=
  fun t=>(spinRegisterSplit P).symm (a t,b t)

def disorderedPathJoinEquiv (P : Finset s) (M : ℕ) :
    (Fin (M+1)→SpinConfig s) ≃
      (Fin (M+1)→SpinConfig P) × (Fin (M+1)→SpinConfig (SpinOutside P)) where
  toFun w := (fun t=>(spinRegisterSplit P (w t)).1,fun t=>(spinRegisterSplit P (w t)).2)
  invFun ab := disorderedPathJoin P ab.1 ab.2
  left_inv w := by funext t; exact (spinRegisterSplit P).symm_apply_apply _
  right_inv ab := by
    apply Prod.ext <;> funext t
    · exact congrArg Prod.fst ((spinRegisterSplit P).apply_symm_apply (ab.1 t,ab.2 t))
    · exact congrArg Prod.snd ((spinRegisterSplit P).apply_symm_apply (ab.1 t,ab.2 t))

private theorem disorderedPathJoin_in (P : Finset s) {M : ℕ}
    (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P))
    (t : Fin (M+1)) (x : P) :
    disorderedPathJoin P a b t x.1 = a t x :=
  congrArg (fun u : SpinConfig P × SpinConfig (SpinOutside P)=>u.1 x)
    ((spinRegisterSplit P).apply_symm_apply (a t,b t))

private theorem disorderedPathJoin_out (P : Finset s) {M : ℕ}
    (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P))
    (t : Fin (M+1)) (x : SpinOutside P) :
    disorderedPathJoin P a b t x.1 = b t x :=
  congrArg (fun u : SpinConfig P × SpinConfig (SpinOutside P)=>u.2 x)
    ((spinRegisterSplit P).apply_symm_apply (a t,b t))

def disorderedPositiveTemporal {M : ℕ} (g t : ℝ) (w : Fin (M+1)→SpinConfig s) : ℝ :=
  ∏ j, ∏ x, transverseKernelFactor (t*g) (w j x) (w (j+1) x)

theorem disorderedPositiveTemporal_split {M : ℕ} (P : Finset s) (g t : ℝ)
    (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
    disorderedPositiveTemporal g t (disorderedPathJoin P a b) =
      disorderedPositiveTemporal g t a * disorderedPositiveTemporal g t b := by
  unfold disorderedPositiveTemporal
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  let f (x : s) := transverseKernelFactor (t*g) (disorderedPathJoin P a b j x)
    (disorderedPathJoin P a b (j+1) x)
  change (∏ x,f x)=_
  rw [← Finset.prod_mul_prod_compl P f]
  have hi : (∏ x∈P,f x)=(∏ x : P,f x.1) := Finset.prod_subtype P (fun x=>Iff.rfl) f
  have ho : (∏ x∈Pᶜ,f x)=(∏ x:SpinOutside P,f x.1) :=
    Finset.prod_subtype Pᶜ (fun x=>by simp) f
  rw [hi,ho]
  simp only [f,disorderedPathJoin_in,disorderedPathJoin_out]

theorem disorderedPositiveTemporal_nonneg {M : ℕ} (g t : ℝ) (hg : 0≤g) (ht : 0≤t)
    (w : Fin (M+1)→SpinConfig s) : 0≤disorderedPositiveTemporal g t w := by
  unfold disorderedPositiveTemporal
  refine Finset.prod_nonneg (fun j _=>Finset.prod_nonneg (fun x _=>?_))
  unfold transverseKernelFactor
  split
  · exact (Real.cosh_pos _).le
  · exact Real.sinh_nonneg_iff.mpr (mul_nonneg ht hg)

theorem disorderedPositiveTemporal_const_pos {M : ℕ} (g t : ℝ) (a : SpinConfig s) :
    0 < disorderedPositiveTemporal (M:=M) g t (fun _=>a) := by
  unfold disorderedPositiveTemporal transverseKernelFactor
  simp only [ite_true]
  exact Finset.prod_pos (fun _ _=>Finset.prod_pos (fun _ _=>Real.cosh_pos _))

end

section
variable {L M : ℕ}

def disorderedPhysicalCondWeight (bnd : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K g t : ℝ) (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) : ℝ :=
  disorderedPositiveTemporal g t a *
  ∏ j, Real.exp (t*disorderedInteriorWeight bnd U (P.image Subtype.val) K (disorderedPathJoin P a b j))

def disorderedPhysicalExteriorFactor (bnd : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K g t : ℝ) (V : SpinCutMatrix (SpinOutside U))
    (b : Fin (M+1)→SpinConfig (SpinOutside P)) : ℂ :=
  (disorderedPositiveTemporal g t b:ℂ) * disorderedMeshExteriorWeight
    (fun a=>exp (t • disorderedExteriorBlock bnd U (P.image Subtype.val) K g V a))
    (disorderedPathJoin P (fun _ _=>false) b)

theorem disorderedPhysicalCondWeight_nonneg (bnd : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K g t : ℝ) (hg : 0≤g) (ht : 0≤t)
    (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
    0≤disorderedPhysicalCondWeight bnd U P K g t a b :=
  mul_nonneg (disorderedPositiveTemporal_nonneg g t hg ht a)
    (Finset.prod_nonneg fun _ _=>(Real.exp_pos _).le)

theorem disorderedPhysicalCondWeight_Q_pos (bnd : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K g t : ℝ) (hg : 0≤g) (ht : 0≤t)
    (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
    0<disorderedWorldlineQ (disorderedPhysicalCondWeight bnd U P K g t) b := by
  unfold disorderedWorldlineQ
  let a₀ : Fin (M+1)→SpinConfig P := fun _ _=>false
  have h₀ : 0<disorderedPhysicalCondWeight bnd U P K g t a₀ b :=
    mul_pos (disorderedPositiveTemporal_const_pos g t (fun _=>false))
      (Finset.prod_pos (fun _ _=>Real.exp_pos _))
  exact h₀.trans_le (Finset.single_le_sum
    (f:=fun a=>disorderedPhysicalCondWeight bnd U P K g t a b)
    (fun a _=>disorderedPhysicalCondWeight_nonneg bnd U P K g t hg ht a b) (Finset.mem_univ a₀))

theorem disorderedPhysical_mesh_weight_factor (bnd : Boundary) (U : Finset (Site L)) (P : Finset U)
    (hSep : ∀ e∈disorderedTouchedBonds bnd (P.image Subtype.val), e⊆U)
    (K g t : ℝ) (V : SpinCutMatrix (SpinOutside U))
    (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
    let w := disorderedPathJoin P a b
    disorderedMeshTransverseWeight (exp (t • disorderedMeshFlip U g)) w *
      disorderedMeshExteriorWeight (fun a=>exp (t • disorderedMeshDiagonal bnd U K g V a)) w =
      (disorderedPhysicalCondWeight bnd U P K g t a b:ℂ) *
        disorderedPhysicalExteriorFactor bnd U P K g t V b := by
  intro w
  have htr :
      disorderedMeshTransverseWeight (exp (t • disorderedMeshFlip U g)) w =
        (disorderedPositiveTemporal g t w:ℂ) := by
    unfold disorderedMeshTransverseWeight disorderedPositiveTemporal
    simp_rw [disorderedMeshPhysical_transverse_entry,Complex.ofReal_prod]
  have hEq (j : Fin (M+1)) :
      disorderedExteriorBlock bnd U (P.image Subtype.val) K g V (w j) =
      disorderedExteriorBlock bnd U (P.image Subtype.val) K g V (disorderedPathJoin P (fun _ _=>false) b j) := by
    apply disorderedExteriorBlock_eq_of_agree_off
    intro z hz
    have hp : z∉P := fun h=>hz (Finset.mem_image.mpr ⟨z,h,rfl⟩)
    exact (disorderedPathJoin_out P a b j ⟨z,hp⟩).trans
      (disorderedPathJoin_out P (fun _ _=>false) b j ⟨z,hp⟩).symm
  have hE : disorderedMeshExteriorWeight
      (fun a=>exp (t • disorderedExteriorBlock bnd U (P.image Subtype.val) K g V a)) w =
      disorderedMeshExteriorWeight
        (fun a=>exp (t • disorderedExteriorBlock bnd U (P.image Subtype.val) K g V a))
        (disorderedPathJoin P (fun _ _=>false) b) := by
    unfold disorderedMeshExteriorWeight
    exact Finset.sum_congr rfl (fun z _=>Finset.prod_congr rfl (fun j _=>by dsimp only; rw [hEq j]))
  rw [htr,disorderedPhysical_path_positive_factor bnd U _ hSep K g t V,hE]
  change (((disorderedPositiveTemporal g t (disorderedPathJoin P a b)):ℝ):ℂ)*_=_
  rw [disorderedPositiveTemporal_split]
  simp only [disorderedPhysicalCondWeight,disorderedPhysicalExteriorFactor,Complex.ofReal_mul]
  ring

end
end TFIMCKG
