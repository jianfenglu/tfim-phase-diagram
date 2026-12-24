module
public import TFIMCKG.DisorderedWorldlineNormalize
/-! An arbitrary exterior operator can be inserted at the time seam of
the actual partially expanded spin path. The spin path still closes,
while the exterior endpoints are contracted with the inserted matrix. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace Filter
open scoped BigOperators Matrix Matrix.Norms.Operator Classical Kronecker Topology

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def disorderedExteriorOpenWeight (D : A→Matrix B B ℂ) :
    (n : ℕ) → A → (Fin n→A) → B → B → (Fin n→B) → ℂ
  | 0, a, _, x, y, _ => D a x y
  | n+1, a, q, x, y, z =>
    D a x (z 0) * disorderedExteriorOpenWeight D n (q 0) (Fin.tail q) (z 0) y (Fin.tail z)

theorem disorderedMesh_open_factor (D : A→Matrix B B ℂ) (T : Matrix A A ℂ)
    (M : ℕ) (a b : A) (x y : B) (q : Fin M→A) (z : Fin M→B) :
    matrixPathWeight (disorderedMeshFactor D T) M (x,a) (y,b) (fun j=>(z j,q j)) =
      disorderedExteriorOpenWeight D M a q x y z * matrixPathWeight T M a b q := by
  induction M generalizing a x with
  | zero => simp [matrixPathWeight,disorderedExteriorOpenWeight,disorderedMeshFactor_entry]
  | succ M ih =>
    rw [matrixPathWeight,disorderedMeshFactor_entry]
    change D a x (z 0) * T a (q 0) *
      matrixPathWeight (disorderedMeshFactor D T) M (z 0,q 0) (y,b) (fun j=>(Fin.tail z j,Fin.tail q j)) = _
    rw [ih,matrixPathWeight,disorderedExteriorOpenWeight]
    ring

def disorderedMeshExteriorMarked {M : ℕ} (D : A→Matrix B B ℂ) (O : Matrix B B ℂ)
    (w : Fin (M+1)→A) : ℂ :=
  ∑ x : B, ∑ z : Fin (M+1)→B,
    O x (z 0) * disorderedExteriorOpenWeight D M (w 0) (Fin.tail w) (z 0) x (Fin.tail z)

theorem disorderedMesh_marked_trace_sum (M : ℕ) (D : A→Matrix B B ℂ)
    (T : Matrix A A ℂ) (O : Matrix B B ℂ) :
    (((O ⊗ₖ (1 : Matrix A A ℂ))) * (disorderedMeshFactor D T)^(M+1)).trace =
      ∑ w : Fin (M+1)→A, disorderedMeshTransverseWeight T w * disorderedMeshExteriorMarked D O w := by
  classical
  let U := disorderedMeshFactor D T
  have hentry (x y : B) (a : A) :
      ((O ⊗ₖ (1 : Matrix A A ℂ)) * U^(M+1)) (x,a) (x,a) =
        ∑ y : B, O x y * (U^(M+1)) (y,a) (x,a) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single a]
    · simp [Matrix.kronecker_apply]
    · intro b _ hb
      simp [Matrix.kronecker_apply,Matrix.one_apply,Ne.symm hb]
    · simp
  have hseg (x y : B) (a : A) :
      (U^(M+1)) (y,a) (x,a) =
        ∑ q : Fin M→A, ∑ z : Fin M→B,
          disorderedExteriorOpenWeight D M a q y x z * matrixPathWeight T M a a q := by
    rw [matrix_pow_apply_eq_sum_paths]
    let e : (Fin M→B×A) ≃ (Fin M→A)×(Fin M→B) :=
      ⟨fun w=>(fun j=>(w j).2,fun j=>(w j).1),fun w j=>(w.2 j,w.1 j),
        fun w=>by funext j; exact Prod.eta (w j),fun _=>rfl⟩
    let f (v : (Fin M→A)×(Fin M→B)) :=
      disorderedExteriorOpenWeight D M a v.1 y x v.2 * matrixPathWeight T M a a v.1
    change _ = ∑ q, ∑ z,f (q,z)
    rw [←Fintype.sum_prod_type f]
    apply Fintype.sum_equiv e
    intro w
    have hw : (fun j=>((e w).2 j,(e w).1 j))=w := by funext j; exact Prod.eta (w j)
    unfold f
    conv_lhs => rw [←hw]
    exact disorderedMesh_open_factor D T M a a y x (e w).1 (e w).2
  change (((O ⊗ₖ (1 : Matrix A A ℂ))) * U^(M+1)).trace = _
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_prod_type]
  change (∑ x : B, ∑ a : A, ((O ⊗ₖ (1: Matrix A A ℂ))*U^(M+1)) (x,a) (x,a)) = _
  let F (a : A) (q : Fin M→A) (x y : B) (z : Fin M→B) :=
    O x y * (disorderedExteriorOpenWeight D M a q y x z * matrixPathWeight T M a a q)
  have hExpanded :
      (∑ x : B, ∑ a : A, ((O ⊗ₖ (1: Matrix A A ℂ))*U^(M+1)) (x,a) (x,a)) =
        ∑ x : B, ∑ a : A, ∑ y : B, ∑ q : Fin M→A, ∑ z : Fin M→B,F a q x y z := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro a _
    rw [hentry x x a]
    apply Finset.sum_congr rfl
    intro y _
    rw [hseg x y a,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
  rw [hExpanded]
  let ea : A × (Fin M→A) ≃ (Fin (M+1)→A) := Fin.consEquiv (fun _=>A)
  let eb : B × (Fin M→B) ≃ (Fin (M+1)→B) := Fin.consEquiv (fun _=>B)
  have hSum (a : A) (q : Fin M→A) (x : B) :
      (∑ y : B, ∑ z : Fin M→B, F a q x y z) =
        ∑ z : Fin (M+1)→B, F a q x (z 0) (Fin.tail z) := by
    rw [←Fintype.sum_prod_type (fun p : B×(Fin M→B)=>F a q x p.1 p.2)]
    exact Fintype.sum_equiv eb _ _ (fun _=>rfl)
  have hswap : (∑ x : B, ∑ a : A, ∑ y : B, ∑ q : Fin M→A, ∑ z : Fin M→B,F a q x y z) =
      ∑ a : A, ∑ q : Fin M→A, ∑ x : B, ∑ y : B, ∑ z : Fin M→B,F a q x y z := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    trans ∑ x : B, ∑ q : Fin M→A, ∑ y : B, ∑ z : Fin M→B,F a q x y z
    · exact Finset.sum_congr rfl (fun x _=>Finset.sum_comm)
    · exact Finset.sum_comm
  rw [hswap]
  simp_rw [hSum]
  let G (p : A×(Fin M→A)) :=
    ∑ x : B, ∑ z : Fin (M+1)→B,F p.1 p.2 x (z 0) (Fin.tail z)
  change (∑ a, ∑ q,G (a,q))=_
  rw [←Fintype.sum_prod_type G]
  apply Fintype.sum_equiv ea
  intro p
  unfold G F
  rw [disorderedMeshExteriorMarked,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hW : disorderedMeshTransverseWeight T (ea p) = matrixPathWeight T M p.1 p.1 p.2 :=
    (matrixPathWeight_eq_cyclicProduct T M p.1 p.2).symm
  rw [hW]
  change O x (z 0) * (disorderedExteriorOpenWeight D M p.1 p.2 (z 0) x (Fin.tail z) *
      matrixPathWeight T M p.1 p.1 p.2) =
    matrixPathWeight T M p.1 p.1 p.2 * (O x (z 0) * disorderedExteriorOpenWeight D M p.1 p.2 (z 0) x (Fin.tail z))
  ring

section Physical

variable {L : ℕ}

def disorderedPhysicalMarkedTraceMesh (bnd : Boundary) (U : Finset (Site L)) (K g : ℝ)
    (V O : SpinCutMatrix (SpinOutside U)) (M : ℕ) : ℂ :=
  let t := ((M:ℝ)+1)⁻¹
  ((O ⊗ₖ (1:SpinCutMatrix U))*((exp (t • Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V)) *
    exp (t • ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g)))^(M+1))).trace

theorem disorderedPhysicalMarkedTraceMesh_eq_path (bnd : Boundary) (U : Finset (Site L)) (K g : ℝ)
    (V O : SpinCutMatrix (SpinOutside U)) (M : ℕ) :
    let t := ((M:ℝ)+1)⁻¹
    disorderedPhysicalMarkedTraceMesh bnd U K g V O M =
      ∑ w : Fin (M+1)→SpinConfig U, disorderedMeshTransverseWeight
        (exp (t • disorderedMeshFlip U g)) w *
      disorderedMeshExteriorMarked (fun a=>exp (t • disorderedMeshDiagonal bnd U K g V a)) O w := by
  intro t
  change ((O ⊗ₖ (1:SpinCutMatrix U))*((exp (t • Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V)) *
    exp (t • ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g)))^(M+1))).trace = _
  rw [disorderedMeshPhysical_transfer,disorderedMesh_marked_trace_sum]

theorem disorderedPhysicalMarkedTraceMesh_tendsto (bnd : Boundary) (U : Finset (Site L)) (K g : ℝ)
    (V O : SpinCutMatrix (SpinOutside U)) :
    Tendsto (disorderedPhysicalMarkedTraceMesh bnd U K g V O) atTop
      (𝓝 ((spinEmbedExterior U O) * exp (-(hamiltonian L bnd K g+spinEmbedExterior U V))).trace) := by
  let X := (O ⊗ₖ (1:SpinCutMatrix U))
  have hc : Continuous (fun A : Matrix (SpinConfig (SpinOutside U) × SpinConfig U)
      (SpinConfig (SpinOutside U) × SpinConfig U) ℂ => (X*A).trace) :=
    (continuous_const.mul continuous_id).matrix_trace
  have h := hc.continuousAt.tendsto.comp
    (tendsto_lieTrotter_exp (Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V))
      ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g))
  change Tendsto (disorderedPhysicalMarkedTraceMesh bnd U K g V O) atTop
    (𝓝 (X * exp (Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V)+
      (1:SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g)).trace) at h
  rw [←disorderedMeshPhysical_exponent,←exteriorRegisterReindex_exp] at h
  have hx : X=exteriorRegisterReindex (disorderedMeshRegister U) (spinEmbedExterior U O) :=
    (disorderedRegister_reindex_exterior U O).symm
  rw [hx,←map_mul,exteriorRegisterReindex_trace] at h
  exact h

end Physical

end TFIMCKG
