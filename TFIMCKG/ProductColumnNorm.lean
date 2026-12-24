module
public import TFIMCKG.ProductPairedQubits
public import TFIMCKG.ProductTransportNumber

/-! The numerical operator norm of a rectangular column and its supremum
over all doubled-Hilbert-space inputs. Relate the representation of physical
superoperators to their pulled-back product-coordinate matrices. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator Kronecker BigOperators
variable {n m κ : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype κ]

omit [DecidableEq n] in
theorem excitationColumnMass_matrix (A : κ→Matrix n n ℂ) (y : n→ℂ) :
    excitationColumnMass A y =
      ‖(WithLp.toLp 2 ((regionalKrausColumn A).mulVec y) : EuclideanSpace ℂ (κ×n))‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type];rfl

theorem excitationColumnMass_le_iff_opNorm (A : κ→Matrix n n ℂ) (c : ℝ) (hc : 0≤c) :
    (∀y,excitationColumnMass A y≤c^2*excitationVectorMass y) ↔ ‖regionalKrausColumn A‖≤c := by
  let T := (Matrix.toEuclideanLin (regionalKrausColumn A)).toContinuousLinearMap
  have he (z : EuclideanSpace ℂ n) : T z=WithLp.toLp 2 ((regionalKrausColumn A).mulVec (WithLp.ofLp z)) := rfl
  change _↔‖T‖≤c
  constructor
  · intro h;apply T.opNorm_le_bound hc;intro v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
    have hh := h (WithLp.ofLp v)
    rw [excitationColumnMass_matrix] at hh
    simpa only [he,mul_pow,EuclideanSpace.norm_sq_eq,excitationVectorMass] using hh
  · intro h y
    have hh := (T.le_opNorm (WithLp.toLp 2 y)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [excitationColumnMass_matrix]
    simpa only [he,mul_pow,EuclideanSpace.norm_sq_eq,excitationVectorMass] using hsq

/-- True star-equivalence of the doubled physical and excitation registers
under the input unitary W. -/
def excitationUnitaryStarEquiv (W : EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ n) :
    Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ :=
  Matrix.toEuclideanCLM.trans (W.symm.conjStarAlgEquiv.trans Matrix.toEuclideanCLM.symm)

theorem excitationUnitaryStarEquiv_apply {a : Type*} [Fintype a] [DecidableEq a]
    (W : EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ (a×a))
    (B : Module.End ℂ (EuclideanSpace ℂ (a×a))) :
    excitationUnitaryStarEquiv W (Matrix.toEuclideanLin.symm B)=excitationPullback W B := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro z
  have hh := LinearEquiv.apply_symm_apply Matrix.toEuclideanLin B
  change (Matrix.toEuclideanCLM (n:=m) (𝕜:=ℂ)) (excitationUnitaryStarEquiv W (Matrix.toEuclideanLin.symm B)) z=_
  rw [excitationUnitaryStarEquiv,StarAlgEquiv.trans_apply,StarAlgEquiv.trans_apply,
    StarAlgEquiv.apply_symm_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  change W.symm ((Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm B)) (W z))=_
  rw [hh,excitationPullback,LinearEquiv.apply_symm_apply];rfl

/-- Computational paired-qubit coordinates for column-first physical
vectorization: first copy is the column and second copy the row. -/
def physicalDoubledRegister (s : Type*) : SpinConfig (s×Bool)≃SpinConfig s×SpinConfig s where
  toFun z := (fun x=>z (x,false),fun x=>z (x,true))
  invFun := fun z p=>if p.2 then z.2 p.1 else z.1 p.1
  left_inv z := by funext ⟨x,b⟩;cases b <;> rfl
  right_inv z := by cases z;rfl

def excitationTransportOnPaired {L : ℕ}
    (W : EuclideanSpace ℂ (ExcConfig (Site L)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (SpinConfig (Site L)×SpinConfig (Site L))) :
    SpinCutMatrix (Site L×Bool)≃⋆ₐ[ℂ]SpinCutMatrix (Site L×Bool) :=
  (regionalMatrixReindex (physicalDoubledRegister (Site L))).trans
    ((excitationUnitaryStarEquiv W).trans (regionalMatrixReindex (excitationQubitRegister (Site L))))

def pairedPhysicalMatrix {L : ℕ} (B : Module.End ℂ (EuclideanSpace ℂ (SpinConfig (Site L)×SpinConfig (Site L)))) :
    SpinCutMatrix (Site L×Bool) :=
  (regionalMatrixReindex (physicalDoubledRegister (Site L))).symm (Matrix.toEuclideanLin.symm B)

theorem excitationTransportOnPaired_apply {L : ℕ}
    (W : EuclideanSpace ℂ (ExcConfig (Site L)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (SpinConfig (Site L)×SpinConfig (Site L)))
    (B : Module.End ℂ (EuclideanSpace ℂ (SpinConfig (Site L)×SpinConfig (Site L)))) :
    excitationTransportOnPaired W (pairedPhysicalMatrix B) =
      regionalMatrixReindex (excitationQubitRegister (Site L)) (excitationPullback W B) := by
  simp only [excitationTransportOnPaired,pairedPhysicalMatrix,StarAlgEquiv.trans_apply,StarAlgEquiv.apply_symm_apply,
    excitationUnitaryStarEquiv_apply]

end TFIMCKG
