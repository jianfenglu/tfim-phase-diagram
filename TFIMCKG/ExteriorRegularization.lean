module
public import TFIMCKG.ExteriorBlockDomination
/-! Actual conditional reference and the full operator sandwich (4.7).
The bias and loss only involve the *interior* Hilbert-space dimension;
the retained exterior may include any quantum memory. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {i o : Type*} [Fintype i] [DecidableEq i] [Nonempty i] [Fintype o] [DecidableEq o] [Nonempty o]

omit [DecidableEq i] [Nonempty i] [Fintype o] [DecidableEq o] [Nonempty o] in
theorem exteriorPartialTrace_entries (X : Matrix (i×o) (i×o) ℂ) (a b : o) :
    exteriorPartialTrace X a b=∑k:i,X (k,a) (k,b) := by simp only [exteriorPartialTrace,Matrix.sum_apply,Matrix.submatrix_apply]

omit [DecidableEq i] [Nonempty i] [DecidableEq o] [Nonempty o] in
theorem exteriorPartialTrace_trace (X : Matrix (i×o) (i×o) ℂ) : (exteriorPartialTrace X).trace=X.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,exteriorPartialTrace_entries,Fintype.sum_prod_type];exact Finset.sum_comm

omit [Fintype o] [DecidableEq o] [Nonempty o] in
theorem exteriorPartialTrace_posDef {X : Matrix (i×o) (i×o) ℂ} (hX : X.PosDef) :
    (exteriorPartialTrace X).PosDef := by
  let k : i := Classical.choice inferInstance
  let P (z:i) := X.submatrix (z,·) (z,·)
  have hp (z:i) : (P z).PosDef := hX.submatrix (e:=fun a:o=>(z,a)) (fun _ _ h=>congrArg Prod.snd h)
  have hh : 0≤∑z∈Finset.univ.erase k,P z := Finset.sum_nonneg (fun z _=>(hp z).posSemidef.nonneg)
  change (∑z,P z).PosDef
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  exact (hp k).add_posSemidef (Matrix.nonneg_iff_posSemidef.mp hh)

def exteriorReference (ρ : FaithfulDensityMatrix (i×o)) : FaithfulDensityMatrix (i×o) where
  matrix := (Fintype.card i:ℝ)⁻¹ • ((1 : Matrix i i ℂ) ⊗ₖ exteriorPartialTrace ρ.matrix)
  posDef := (Matrix.PosDef.one.kronecker (exteriorPartialTrace_posDef ρ.posDef)).smul (by positivity)
  trace_one := by
    rw [Matrix.trace_smul,Matrix.trace_kronecker,Matrix.trace_one,exteriorPartialTrace_trace,ρ.trace_one,mul_one,Complex.real_smul]
    push_cast;exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

omit [DecidableEq o] [Nonempty o] in
theorem exteriorPartialTrace_reference (ρ : FaithfulDensityMatrix (i×o)) :
    exteriorPartialTrace (exteriorReference ρ).matrix=exteriorPartialTrace ρ.matrix := by
  ext a b
  rw [exteriorPartialTrace_entries]
  change ∑k:i, ((Fintype.card i:ℝ)⁻¹ • ((1:Matrix i i ℂ) ⊗ₖ exteriorPartialTrace ρ.matrix)) (k,a) (k,b)=_
  simp only [Matrix.smul_apply,Matrix.kronecker_apply,Matrix.one_apply_eq,one_mul,Complex.real_smul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]

omit [Nonempty o] in
theorem exteriorReference_domination (ρ τ : FaithfulDensityMatrix (i×o))
    (hm : exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix) :
    τ.matrix≤(Fintype.card i:ℝ)^2 • (exteriorReference ρ).matrix := by
  have h := exterior_partial_trace_domination τ.posDef.posSemidef
  rw [hm] at h
  change _≤(Fintype.card i:ℝ)^2 • ((Fintype.card i:ℝ)⁻¹ • _)
  rwa [smul_smul,pow_two,mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),mul_one]

omit [Nonempty i] [DecidableEq o] [Nonempty o] in
theorem exteriorPartialTrace_trace_pair (X : Matrix (i×o) (i×o) ℂ) (A : Matrix o o ℂ) :
    (X*((1:Matrix i i ℂ)⊗ₖA)).trace=((exteriorPartialTrace X)*A).trace := by
  classical
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,
    exteriorPartialTrace_entries,Finset.sum_mul]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

def exteriorMixture (ρ : FaithfulDensityMatrix (i×o)) (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) : FaithfulDensityMatrix (i×o) where
  matrix := (1-δ) • ρ.matrix+δ • (exteriorReference ρ).matrix
  posDef := by
    rw [add_comm]
    exact ((exteriorReference ρ).posDef.smul hδ).add_posSemidef (ρ.posDef.posSemidef.smul (sub_nonneg.mpr hδ1))
  trace_one := by
    rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,ρ.trace_one,(exteriorReference ρ).trace_one,
      Complex.real_smul,Complex.real_smul];push_cast;ring

omit [Nonempty o] in
theorem exteriorMixture_sandwich (ρ : FaithfulDensityMatrix (i×o)) (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) :
    let s := exteriorReference ρ
    let r := exteriorMixture ρ δ hδ hδ1
    exteriorPartialTrace r.matrix=exteriorPartialTrace ρ.matrix ∧ δ • s.matrix≤r.matrix ∧
      r.matrix≤(Fintype.card i:ℝ)^2 • s.matrix ∧
      ∀τ : FaithfulDensityMatrix (i×o),exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix →
        τ.matrix≤(Fintype.card i:ℝ)^2 • s.matrix := by
  intro s r
  have hpartial : exteriorPartialTrace r.matrix=exteriorPartialTrace ρ.matrix := by
    ext a b
    change exteriorPartialTrace ((1-δ) • ρ.matrix+δ • s.matrix) a b=_
    rw [exteriorPartialTrace_entries]
    simp only [Matrix.add_apply,Matrix.smul_apply,Finset.sum_add_distrib,←Finset.smul_sum,
      ←exteriorPartialTrace_entries,show exteriorPartialTrace s.matrix=exteriorPartialTrace ρ.matrix from exteriorPartialTrace_reference ρ,←add_smul,sub_add_cancel,one_smul]
  refine ⟨hpartial,?_,exteriorReference_domination ρ r hpartial,exteriorReference_domination ρ⟩
  exact le_add_of_nonneg_left (smul_nonneg (sub_nonneg.mpr hδ1) ρ.posDef.posSemidef.nonneg)

end TFIMCKG
