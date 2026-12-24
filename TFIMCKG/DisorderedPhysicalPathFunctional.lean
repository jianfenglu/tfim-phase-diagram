module
public import TFIMCKG.DisorderedSameMeshPhysical
public import TFIMCKG.DisorderedResamplingSupport
/-! The physical signed observable functional is derived from the exact
input transfer, not an independently supplied signed measure. Both
normalization and the same-mesh subset variation use the same partition. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped BigOperators Classical Matrix Matrix.Norms.Operator

def disorderedTransposePath {U : Type*} {M : ℕ}
    (w : Fin (M+1)→SpinConfig U) : U→(Fin (M+1)→Bool) := fun x j=>w j x

variable {L M : ℕ}

def disorderedPhysicalPathMass (bnd : Boundary) (U : Finset (Site L)) (K g : ℝ)
    (V : SpinCutMatrix (SpinOutside U)) (M : ℕ)
    (w : Fin (M+1)→SpinConfig U) : ℂ :=
  let t := ((M:ℝ)+1)⁻¹
  disorderedMeshTransverseWeight (exp (t • disorderedMeshFlip U g)) w *
    disorderedMeshExteriorWeight (fun a=>exp (t • disorderedMeshDiagonal bnd U K g V a)) w

def disorderedPhysicalPathFunctional (bnd : Boundary) (U : Finset (Site L)) (K g : ℝ)
    (V : SpinCutMatrix (SpinOutside U)) (M : ℕ) :
      ((U→(Fin (M+1)→Bool))→ℝ) →ₗ[ℝ] ℂ where
  toFun F := ∑ w, (disorderedPhysicalPathMass bnd U K g V M w /
    disorderedPhysicalTraceMesh bnd U K g V M) * (F (disorderedTransposePath w):ℂ)
  map_add' F G := by
    simp only [Pi.add_apply,Complex.ofReal_add,mul_add,Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,
      Complex.real_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring

theorem disorderedPhysicalPathFunctional_split (bnd : Boundary) (U : Finset (Site L))
    (P : Finset U) (hSep : ∀ e∈disorderedTouchedBonds bnd (P.image Subtype.val),e⊆U)
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U))
    (F : (U→(Fin (M+1)→Bool))→ℝ) :
    let t := ((M:ℝ)+1)⁻¹
    disorderedPhysicalPathFunctional bnd U K g V M F =
      disorderedWorldlineAverage (disorderedPhysicalCondWeight bnd U P K g t)
        (disorderedPhysicalExteriorFactor bnd U P K g t V)
        (fun a b=> (F (disorderedTransposePath (disorderedPathJoin P a b)):ℂ)) := by
  intro t
  let W := disorderedPhysicalCondWeight (M:=M) bnd U P K g t
  let C := disorderedPhysicalExteriorFactor (M:=M) bnd U P K g t V
  let Z := disorderedPhysicalTraceMesh bnd U K g V M
  let e := (disorderedPathJoinEquiv P M).trans (Equiv.prodComm _ _)
  change (∑ w,disorderedPhysicalPathMass bnd U K g V M w/Z*(F (disorderedTransposePath w):ℂ))=_
  have hMass : Z=disorderedWorldlineMass W C :=
    disorderedPhysicalTraceMesh_eq_mass bnd U P hSep K g V M
  simp_rw [div_mul_eq_mul_div,←Finset.sum_div]
  unfold disorderedWorldlineAverage
  rw [hMass]
  congr 1
  let f (p : (Fin (M+1)→SpinConfig (SpinOutside P)) × (Fin (M+1)→SpinConfig P)) :=
    (W p.2 p.1:ℂ)*C p.1*(F (disorderedTransposePath (disorderedPathJoin P p.2 p.1)):ℂ)
  change _=∑ b,∑ a,f (b,a)
  rw [←Fintype.sum_prod_type f]
  apply Fintype.sum_equiv e
  intro w
  have hw : disorderedPathJoin P (e w).2 (e w).1=w :=
    (disorderedPathJoinEquiv P M).symm_apply_apply w
  unfold f
  have h := disorderedPhysical_mesh_weight_factor bnd U P hSep K g t V (e w).2 (e w).1
  change disorderedPhysicalPathMass bnd U K g V M (disorderedPathJoin P (e w).2 (e w).1) =
    (W (e w).2 (e w).1:ℂ)*C (e w).1 at h
  rw [hw] at h ⊢
  rw [h]


theorem disorderedPhysicalPathMass_sum (bnd : Boundary) (U : Finset (Site L)) (K g : ℝ)
    (V : SpinCutMatrix (SpinOutside U)) :
    ∑ w,disorderedPhysicalPathMass bnd U K g V M w = disorderedPhysicalTraceMesh bnd U K g V M := by
  unfold disorderedPhysicalTraceMesh
  dsimp only
  rw [disorderedMeshPhysical_transfer,disorderedMesh_trace_sum]
  rfl

theorem disorderedPhysicalPathFunctional_const (bnd : Boundary) (U : Finset (Site L)) (K g : ℝ)
    (V : SpinCutMatrix (SpinOutside U))
    (hZ : disorderedPhysicalTraceMesh bnd U K g V M≠0) (u : ℝ) :
    disorderedPhysicalPathFunctional bnd U K g V M (fun _=>u)=(u:ℂ) := by
  change (∑ w,disorderedPhysicalPathMass bnd U K g V M w /
      disorderedPhysicalTraceMesh bnd U K g V M * (u:ℂ))=_
  rw [←Finset.sum_mul,←Finset.sum_div,disorderedPhysicalPathMass_sum,div_self hZ,one_mul]

theorem disorderedPhysicalPathFunctional_variation (bnd : Boundary)
    (U : Finset (Site L)) (P : Finset U) (K g : ℝ) (hg : 0≤g)
    (V : SpinCutMatrix (SpinOutside U)) (hV : V.IsHermitian)
    (F : (U→(Fin (M+1)→Bool))→ℝ) (hF : ∀ a,|F a|≤1)
    (hSup : disorderedSupported P F) :
    ‖disorderedPhysicalPathFunctional bnd U K g V M F‖≤Real.cosh g^P.card := by
  let Z := disorderedPhysicalTraceMesh bnd U K g V M
  let wgt := disorderedPhysicalPathMass bnd U K g V M
  let e := disorderedPathJoinEquiv P M
  let G (a : Fin (M+1)→SpinConfig P) :=
    F (disorderedTransposePath (disorderedPathJoin P a (fun _ _=>false)))
  have hAgree (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
      F (disorderedTransposePath (disorderedPathJoin P a b))=G a := by
    apply hSup
    intro x hx
    funext j
    change disorderedPathJoin P a b j x=disorderedPathJoin P a (fun _ _=>false) j x
    have he (c : Fin (M+1)→SpinConfig (SpinOutside P)) :
        disorderedPathJoin P a c j x=a j ⟨x,hx⟩ :=
      congrArg (fun z : SpinConfig P × SpinConfig (SpinOutside P)=>z.1 ⟨x,hx⟩)
        ((spinRegisterSplit P).apply_symm_apply (a j,c j))
    rw [he,he]
  have hEq : disorderedPhysicalPathFunctional bnd U K g V M F =
      ∑ a : Fin (M+1)→SpinConfig P,
        ((∑ b,wgt (disorderedPathJoin P a b))/Z)*(G a:ℂ) := by
    let f (p : (Fin (M+1)→SpinConfig P) × (Fin (M+1)→SpinConfig (SpinOutside P))) :=
      (wgt (disorderedPathJoin P p.1 p.2)/Z)*(G p.1:ℂ)
    change (∑ w,(wgt w/Z)*(F (disorderedTransposePath w):ℂ))=_
    simp_rw [Finset.sum_div,Finset.sum_mul]
    change _=∑ a,∑ b,f (a,b)
    rw [←Fintype.sum_prod_type f]
    apply Fintype.sum_equiv e
    intro w
    have hw : disorderedPathJoin P (e w).1 (e w).2=w :=
      (disorderedPathJoinEquiv P M).symm_apply_apply w
    unfold f
    rw [←hAgree (e w).1 (e w).2,hw]
  rw [hEq]
  calc
    _ ≤ ∑ a : Fin (M+1)→SpinConfig P,‖((∑ b,wgt (disorderedPathJoin P a b))/Z)*(G a:ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a : Fin (M+1)→SpinConfig P,‖(∑ b,wgt (disorderedPathJoin P a b))/Z‖ := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      have h : ‖(G a:ℂ)‖≤1 := by
        simpa only [Complex.norm_real,Real.norm_eq_abs,G] using
          hF (disorderedTransposePath (disorderedPathJoin P a (fun _ _=>false)))
      exact mul_le_of_le_one_right (norm_nonneg _) h
    _ ≤ _ := disorderedPhysicalTraceMesh_marginal_variation bnd U P K g hg V hV M

end TFIMCKG
