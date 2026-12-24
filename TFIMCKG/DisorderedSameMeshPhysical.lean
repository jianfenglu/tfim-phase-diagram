module
public import TFIMCKG.DisorderedSameMeshMarginal
/-! Same-mesh arbitrary-strength exterior variation on every retained
subset of spin coordinates. This is not a comparison of differently
regrouped Trotter approximants. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker Classical

private theorem disorderedSymmetrize_exterior_path {I E : Type*} [Fintype E] [DecidableEq E]
    (R : Matrix E E ℂ) (hR : IsUnit R) (D : I→Matrix E E ℂ) (L : List I) :
    ((L.map (fun i=>R*D i*R)).prod).trace =
      ((L.map (fun i=>D i*(R*R))).prod).trace := by
  let X := (L.map (fun i=>R*D i*R)).prod
  let Y := (L.map (fun i=>D i*(R*R))).prod
  let R' : Matrix E E ℂ := ↑(hR.unit⁻¹)
  have hU : (↑hR.unit : Matrix E E ℂ)=R := hR.unit_spec
  have hRR' : R*R'=1 := by
    calc
      R*R' = (↑hR.unit : Matrix E E ℂ)*R' := congrArg (fun x=>x*R') hU.symm
      _ = 1 := Units.mul_inv hR.unit
  have hR'R : R'*R=1 := by
    calc
      R'*R = R'*(↑hR.unit : Matrix E E ℂ) := congrArg (fun x=>R'*x) hU.symm
      _ = 1 := Units.inv_mul hR.unit
  have hXY : X*R=R*Y := by
    dsimp only [X,Y]
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons,List.prod_cons]
      calc
        _ = (R*D i*R) * ((L.map (fun k=>R*D k*R)).prod * R) := by noncomm_ring
        _ = _ := by rw [ih]; noncomm_ring
  have hX : X=R*Y*R' := by
    rw [←hXY,mul_assoc,hRR',mul_one]
  change X.trace=Y.trace
  rw [hX,Matrix.trace_mul_comm,←mul_assoc,hR'R,one_mul]

private theorem disorderedBlockDiagonal_posDef {A E : Type*}
    [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E] [Nonempty E]
    (D : A→Matrix E E ℂ) (hD : ∀ a,(D a).PosDef) : (Matrix.blockDiagonal D).PosDef := by
  let H := fun a=>CFC.log (D a)
  let +nondep : NormedAlgebra ℚ (Matrix E E ℂ) := .restrictScalars ℚ ℂ _
  have hH : (Matrix.blockDiagonal H).IsHermitian := by
    change (Matrix.blockDiagonal H)ᴴ=Matrix.blockDiagonal H
    rw [Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext (fun a=>
      (show (H a).IsHermitian from IsSelfAdjoint.log).eq))
  have hx : exp (Matrix.blockDiagonal H)=Matrix.blockDiagonal D := by
    rw [Matrix.exp_blockDiagonal]
    congr 1
    funext a
    rw [Pi.coe_exp H a]
    exact CFC.exp_log _ (hD a).isStrictlyPositive
  rw [←hx]
  simpa only [gibbsWeight,neg_neg] using gibbsWeight_posDef (-(Matrix.blockDiagonal H)) hH.neg

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] [Nonempty E]

theorem disordered_sameMesh_physical_subset_variation (P : Finset S)
    (D : SpinConfig S→Matrix E E ℂ) (hD : ∀ a,(D a).PosDef) (g : ℝ) (hg : 0≤g) (M : ℕ) :
    let t := ((M:ℝ)+1)⁻¹
    let T := exp (t • disorderedMeshFlip S g)
    let Z := ((disorderedMeshFactor D T)^(M+1)).trace
    (∑ a : Fin (M+1)→SpinConfig P, ‖(∑ b : Fin (M+1)→SpinConfig (SpinOutside P),
      disorderedMeshTransverseWeight T (disorderedPathJoin P a b)*
      disorderedMeshExteriorWeight D (disorderedPathJoin P a b))/Z‖)≤Real.cosh g^P.card := by
  intro t T Z
  let T₁ := exp (t • disorderedMeshFlip P g)
  let T₂ := exp (t • disorderedMeshFlip (SpinOutside P) g)
  let D₀ (a : SpinConfig P) := Matrix.blockDiagonal (fun b=>D ((spinRegisterSplit P).symm (a,b)))
  let G := (1:Matrix E E ℂ) ⊗ₖ T₂
  let R := CFC.sqrt G
  let A (a : SpinConfig P) := R*D₀ a*R
  have hT₂ : T₂.PosDef := by
    have h : (t • disorderedMeshFlip (SpinOutside P) g).IsHermitian :=
      (disorderedMeshFlip_hermitian g).smul (by simp [IsSelfAdjoint])
    simpa only [T₂,gibbsWeight,neg_neg] using gibbsWeight_posDef (-(t • disorderedMeshFlip (SpinOutside P) g)) h.neg
  have hG : G.PosDef := Matrix.PosDef.one.kronecker hT₂
  have hR : R.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (hG.isStrictlyPositive.sqrt G)
  have hR₀ : Rᴴ=R := hR.isHermitian.eq
  have hRR : R*R=G := CFC.sqrt_mul_sqrt_self _ hG.posSemidef.nonneg
  have hA (a : SpinConfig P) : (A a).PosDef := by
    have h := disorderedBlockDiagonal_posDef (fun b=>D ((spinRegisterSplit P).symm (a,b))) (fun b=>hD _)
    simpa only [A,hR₀] using h.conjTranspose_mul_mul_same hR.mulVec_injective
  have hPath (a : Fin (M+1)→SpinConfig P) :
      disorderedMeshExteriorWeight (disorderedProjectedExteriorTransfer P D T₂) a =
          disorderedMeshExteriorWeight A a := by
    calc
      _ = (((List.finRange (M+1)).map (fun j=>D₀ (a j)*G)).prod).trace :=
        (disorderedOrderedProduct_trace M (fun j=>D₀ (a j)*G)).symm
      _ = (((List.finRange (M+1)).map (fun j=>R*D₀ (a j)*R)).prod).trace := by
        rw [←hRR]
        exact (disorderedSymmetrize_exterior_path R hR.isUnit (D₀ ∘ a) (List.finRange (M+1))).symm
      _ = _ := disorderedOrderedProduct_trace M (fun j=>A (a j))
  have hZ : Z=((disorderedMeshFactor A T₁)^(M+1)).trace := by
    change ((disorderedMeshFactor D T)^(M+1)).trace=_
    rw [disordered_sameMesh_marginal_normalizer P D g t M,
      disorderedMesh_trace_sum M,disorderedMesh_trace_sum M]
    exact Finset.sum_congr rfl (fun w _=>congrArg (disorderedMeshTransverseWeight T₁ w*·) (hPath w))
  have hWeight (a : Fin (M+1)→SpinConfig P) :
      (∑ b : Fin (M+1)→SpinConfig (SpinOutside P),
          disorderedMeshTransverseWeight T (disorderedPathJoin P a b)*
          disorderedMeshExteriorWeight D (disorderedPathJoin P a b)) =
        disorderedMeshTransverseWeight T₁ a * disorderedMeshExteriorWeight A a := by
    exact (disordered_sameMesh_marginal_path P D g t a).trans
      (congrArg (disorderedMeshTransverseWeight T₁ a*·) (hPath a))
  simp_rw [hWeight]
  rw [hZ]
  simpa only [Fintype.card_coe] using disorderedSameMesh_normalized_variation P A hA g hg M

/-- Apply the same-mesh bound to the manuscript's original perturbed
TFIM transfer, with no requirement on the exterior perturbation's norm. -/
theorem disorderedPhysicalTraceMesh_marginal_variation {L : ℕ} (bnd : Boundary)
    (U : Finset (Site L)) (P : Finset U) (K g : ℝ) (hg : 0≤g)
    (V : SpinCutMatrix (SpinOutside U)) (hV : V.IsHermitian) (M : ℕ) :
    let t := ((M:ℝ)+1)⁻¹
    let T := exp (t • disorderedMeshFlip U g)
    let D := fun s=>exp (t • disorderedMeshDiagonal bnd U K g V s)
    let Z := disorderedPhysicalTraceMesh bnd U K g V M
    (∑ a : Fin (M+1)→SpinConfig P, ‖(∑ b : Fin (M+1)→SpinConfig (SpinOutside P),
      disorderedMeshTransverseWeight T (disorderedPathJoin P a b)*
      disorderedMeshExteriorWeight D (disorderedPathJoin P a b))/Z‖)≤Real.cosh g^P.card := by
  intro t T D Z
  have hD (s : SpinConfig U) : (D s).PosDef := by
    have h := (disorderedMeshDiagonal_hermitian bnd U K g V hV s).smul
      (show IsSelfAdjoint t by simp [IsSelfAdjoint])
    simpa only [D,gibbsWeight,neg_neg] using
      gibbsWeight_posDef (-(t • disorderedMeshDiagonal bnd U K g V s)) h.neg
  have hZ : Z=((disorderedMeshFactor D T)^(M+1)).trace := by
    change ((exp (t • Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V)) *
      exp (t • ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g)))^(M+1)).trace=_
    rw [disorderedMeshPhysical_transfer]
  rw [hZ]
  exact disordered_sameMesh_physical_subset_variation P D hD g hg M

end TFIMCKG
