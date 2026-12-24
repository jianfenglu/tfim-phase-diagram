module
public import TFIMCKG.ExteriorRegionalIdleFaithful

/-! Literal physical register augmented by an arbitrary finite passive
reference, grouped with the exterior rather than the updated sites. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker
variable {s m : Type*} [Fintype s] [DecidableEq s]
  [Fintype m] [DecidableEq m] [Nonempty m]

def exteriorRegionalIdleAssoc (B : Finset s) :
    ((SpinConfig B×SpinConfig (SpinOutside B))×m) ≃ SpinConfig B×(SpinConfig (SpinOutside B)×m) :=
  Equiv.prodAssoc _ _ _

def exteriorRegionalIdleTensor (B : Finset s) :
    SpinCutMatrix s→⋆ₐ[ℂ]Matrix (SpinConfig B×(SpinConfig (SpinOutside B)×m))
      (SpinConfig B×(SpinConfig (SpinOutside B)×m)) ℂ :=
  (exteriorRegisterReindex (exteriorRegionalIdleAssoc (m:=m) B)).toStarAlgHom.comp
    ((physicalIdleEmbedding (m:=m)).comp (exteriorRegisterReindex (spinRegisterSplit B)).toStarAlgHom)

theorem exterior_regional_idle_tensor_injective (B : Finset s) :
    Function.Injective (exteriorRegionalIdleTensor (m:=m) B) :=
  (exteriorRegisterReindex (exteriorRegionalIdleAssoc (m:=m) B)).injective.comp
    (physicalIdleEmbedding_injective.comp (exteriorRegisterReindex (spinRegisterSplit B)).injective)

theorem exterior_regional_idle_tensor_inside (B : Finset s) (A : SpinCutMatrix B) :
    exteriorRegionalIdleTensor (m:=m) B (spinEmbedInterior B A)=physicalIdleEmbedding A := by
  let e := exteriorRegionalIdleAssoc (m:=m) B
  change exteriorRegisterReindex e (physicalIdleEmbedding (m:=m)
    (exteriorRegisterReindex (spinRegisterSplit B) (spinEmbedInterior B A)))=_
  rw [exterior_reindex_idle]
  ext ⟨x,y,z⟩ ⟨x',y',z'⟩
  change (A x x'*(1:SpinCutMatrix (SpinOutside B)) y y')*(1:Matrix m m ℂ) z z'=
    A x x'*(1:Matrix (SpinConfig (SpinOutside B)×m) _ ℂ) (y,z) (y',z')
  rw [←Matrix.one_kronecker_one,Matrix.kronecker_apply,mul_assoc]

theorem exterior_regional_idle_tensor_add_exterior (B : Finset s)
    (V : SpinCutMatrix (SpinOutside B)) :
    exteriorRegisterReindex (exteriorRegionalIdleAssoc (m:=m) B)
      (physicalIdleEmbedding (m:=m) ((1:SpinCutMatrix B)⊗ₖV))=
        (1:SpinCutMatrix B)⊗ₖ(physicalIdleEmbedding (m:=m) V) := by
  ext ⟨x,y,z⟩ ⟨x',y',z'⟩
  change ((1:SpinCutMatrix B) x x'*V y y')*(1:Matrix m m ℂ) z z'=
    (1:SpinCutMatrix B) x x'*(V y y'*(1:Matrix m m ℂ) z z')
  exact mul_assoc _ _ _

theorem exterior_regional_idle_tensor_hamiltonian {L : ℕ} (B : Finset (Site L))
    (b : Boundary) (K g : ℝ) :
    ∃ V : Matrix (SpinConfig (SpinOutside B)×m) (SpinConfig (SpinOutside B)×m) ℂ,
      exteriorRegionalIdleTensor (m:=m) B (hamiltonian L b K g)=
        exteriorRegionalIdleTensor (m:=m) B (exteriorTouchedHamiltonian L b B K g)
          +(1:SpinCutMatrix B)⊗ₖV := by
  obtain ⟨V,hV⟩ := exterior_hamiltonian_tensor_split L b B K g
  refine ⟨physicalIdleEmbedding V,?_⟩
  let e := exteriorRegionalIdleAssoc (m:=m) B
  change exteriorRegisterReindex e (physicalIdleEmbedding (m:=m)
    (exteriorRegisterReindex (spinRegisterSplit B) (hamiltonian L b K g)))=
      exteriorRegisterReindex e (physicalIdleEmbedding (m:=m)
        (exteriorRegisterReindex (spinRegisterSplit B) (exteriorTouchedHamiltonian L b B K g)))
        +(1:SpinCutMatrix B)⊗ₖ(physicalIdleEmbedding (m:=m) V)
  rw [hV,map_add,map_add]
  unfold e
  exact congrArg (_ + ·) (exterior_regional_idle_tensor_add_exterior (m:=m) B V)

/-- Amplified Theorem 4.1 for the physical uncut model. The only changes
to the original normalized Gibbs state are literal tensor and reindex. -/
def exterior_regional_theorem41_idle (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g : ℝ)
    (ρ τ : FaithfulDensityMatrix (SpinConfig B×(SpinConfig (SpinOutside B)×m)))
    (hρτ : exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix)
    {η : ℝ} (hη : 0<η) (hη₁ : η≤1) :=
  exterior_regional_variational_tuned_faithful L B b K g (exteriorRegionalIdleTensor (m:=m) B)
    (exterior_regional_idle_tensor_injective B) (exterior_regional_idle_tensor_inside B)
    (exterior_regional_idle_tensor_hamiltonian (m:=m) B b K g) ρ τ hρτ hη hη₁

end TFIMCKG
