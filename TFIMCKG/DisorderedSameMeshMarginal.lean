module
public import TFIMCKG.DisorderedSameMeshVariation
public import TFIMCKG.DisorderedWorldlineConditional
/-! Exact projection from a fixed original Trotter mesh. Summing the
unretained physical spin paths produces an exterior TRANSFER product,
not the exponential of a regrouped Hamiltonian. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker Classical

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

def disorderedProjectedExteriorTransfer (P : Finset S) (D : SpinConfig S→Matrix E E ℂ)
    (R : SpinCutMatrix (SpinOutside P)) (a : SpinConfig P) :
    Matrix (E×SpinConfig (SpinOutside P)) (E×SpinConfig (SpinOutside P)) ℂ :=
  disorderedMeshFactor (fun b=>D ((spinRegisterSplit P).symm (a,b))) R

theorem disorderedProjectedExteriorTransfer_path (P : Finset S) (D : SpinConfig S→Matrix E E ℂ)
    (R : SpinCutMatrix (SpinOutside P)) {M : ℕ} (a : Fin (M+1)→SpinConfig P) :
    disorderedMeshExteriorWeight (disorderedProjectedExteriorTransfer P D R) a =
      ∑ b : Fin (M+1)→SpinConfig (SpinOutside P),
        disorderedMeshTransverseWeight R b*disorderedMeshExteriorWeight D (disorderedPathJoin P a b) := by
  unfold disorderedMeshExteriorWeight
  simp_rw [Finset.mul_sum]
  let e : (Fin (M+1)→E×SpinConfig (SpinOutside P)) ≃
      (Fin (M+1)→SpinConfig (SpinOutside P))×(Fin (M+1)→E) :=
    ⟨fun z=>(fun t=>(z t).2,fun t=>(z t).1),fun p t=>(p.2 t,p.1 t),
      fun z=>by funext t;exact Prod.eta (z t),fun _=>rfl⟩
  rw [←Fintype.sum_prod_type (fun p : (Fin (M+1)→SpinConfig (SpinOutside P))×(Fin (M+1)→E)=>
    disorderedMeshTransverseWeight R p.1 *
      ∏ t, D (disorderedPathJoin P a p.1 t) (p.2 t) (p.2 (t+1)))]
  apply Fintype.sum_equiv e
  intro z
  have hElt (t : Fin (M+1)) :
      disorderedProjectedExteriorTransfer P D R (a t) (z t) (z (t+1)) =
        D (disorderedPathJoin P a (fun t=>(z t).2) t) (z t).1 (z (t+1)).1*
          R (z t).2 (z (t+1)).2 := by
    unfold disorderedProjectedExteriorTransfer disorderedPathJoin
    exact disorderedMeshFactor_entry _ _ _ _ _ _
  simp only [e,Equiv.coe_fn_mk,hElt,Finset.prod_mul_distrib,disorderedMeshTransverseWeight]
  ring

private theorem disorderedSameMesh_transverse_path {S' : Type*} [Fintype S'] [DecidableEq S'] {M : ℕ}
    (g t : ℝ) (w : Fin (M+1)→SpinConfig S') :
    disorderedMeshTransverseWeight (exp (t • disorderedMeshFlip S' g)) w=
      (disorderedPositiveTemporal g t w:ℂ) := by
  unfold disorderedMeshTransverseWeight disorderedPositiveTemporal
  simp_rw [disorderedSameMesh_transverse_entry,Complex.ofReal_prod]

theorem disordered_sameMesh_marginal_path (P : Finset S) (D : SpinConfig S→Matrix E E ℂ)
    (g t : ℝ) {M : ℕ} (a : Fin (M+1)→SpinConfig P) :
    let T := exp (t • disorderedMeshFlip S g)
    let T₁ := exp (t • disorderedMeshFlip P g)
    let T₂ := exp (t • disorderedMeshFlip (SpinOutside P) g)
    (∑ b : Fin (M+1)→SpinConfig (SpinOutside P),
      disorderedMeshTransverseWeight T (disorderedPathJoin P a b) *
        disorderedMeshExteriorWeight D (disorderedPathJoin P a b)) =
      disorderedMeshTransverseWeight T₁ a *
        disorderedMeshExteriorWeight (disorderedProjectedExteriorTransfer P D T₂) a := by
  intro T T₁ T₂
  rw [disorderedProjectedExteriorTransfer_path,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [T,T₁,T₂]
  rw [disorderedSameMesh_transverse_path g t (disorderedPathJoin P a b),
    disorderedSameMesh_transverse_path g t a,disorderedSameMesh_transverse_path g t b,
    disorderedPositiveTemporal_split,Complex.ofReal_mul,mul_assoc]

theorem disordered_sameMesh_marginal_normalizer (P : Finset S) (D : SpinConfig S→Matrix E E ℂ)
    (g t : ℝ) (M : ℕ) :
    let T := exp (t • disorderedMeshFlip S g)
    let T₁ := exp (t • disorderedMeshFlip P g)
    let T₂ := exp (t • disorderedMeshFlip (SpinOutside P) g)
    ((disorderedMeshFactor D T)^(M+1)).trace =
      ((disorderedMeshFactor (disorderedProjectedExteriorTransfer P D T₂) T₁)^(M+1)).trace := by
  intro T T₁ T₂
  rw [disorderedMesh_trace_sum M,disorderedMesh_trace_sum M]
  rw [← Finset.sum_congr rfl (fun a _=>disordered_sameMesh_marginal_path P D g t a)]
  let f (p : (Fin (M+1)→SpinConfig P)×(Fin (M+1)→SpinConfig (SpinOutside P))) :=
    disorderedMeshTransverseWeight T (disorderedPathJoin P p.1 p.2)*
      disorderedMeshExteriorWeight D (disorderedPathJoin P p.1 p.2)
  change _ = ∑ a : Fin (M+1)→SpinConfig P,∑ b : Fin (M+1)→SpinConfig (SpinOutside P),f (a,b)
  rw [←Fintype.sum_prod_type f]
  exact Fintype.sum_equiv (disorderedPathJoinEquiv P M) _ _ (fun w=>by
    dsimp only [f]
    change _ = disorderedMeshTransverseWeight T ((disorderedPathJoinEquiv P M).symm
      (disorderedPathJoinEquiv P M w))*disorderedMeshExteriorWeight D ((disorderedPathJoinEquiv P M).symm
      (disorderedPathJoinEquiv P M w))
    rw [(disorderedPathJoinEquiv P M).symm_apply_apply])

end TFIMCKG
