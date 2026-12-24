module
public import TFIMCKG.DisorderedLPPLFiniteCases
public import TFIMCKG.ExteriorLocalEquilibriumPhysical
/-! At zero spatial coupling the exact quantum Gibbs tilt on the
exterior leaves every interior expectation unchanged, including at
zero transverse field. This does not use a path-space approximation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped Classical BigOperators Matrix Kronecker Matrix.Norms.L2Operator

theorem disorderedGibbsFlip_hermitian (S : Type*) [Fintype S] [DecidableEq S] (g : ℝ) :
    (disorderedMeshFlip S g).IsHermitian := by
  unfold disorderedMeshFlip
  apply Matrix.IsHermitian.smul
  · generalize (Finset.univ : Finset S)=T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      rw [Finset.sum_insert hx]
      exact Matrix.IsHermitian.add (pauliX_conjTranspose x) ih
  · simp [IsSelfAdjoint]

private theorem disorderedExpTensorSum {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (F : Matrix A A ℂ) (G : Matrix B B ℂ) :
    exp ((F⊗ₖ(1:Matrix B B ℂ))+((1:Matrix A A ℂ)⊗ₖG))=exp F⊗ₖexp G := by
  let L := physicalIdleEmbedding (n:=A) (m:=B)
  let R := exteriorFirstIdleEmbedding (a:=A) (n:=B)
  have hL : exp (L F)=L (exp F) := by
    let +nondep : NormedAlgebra ℚ (Matrix A A ℂ) := .restrictScalars ℚ ℂ _
    let +nondep : NormedAlgebra ℚ (Matrix (A×B) (A×B) ℂ) := .restrictScalars ℚ ℂ _
    exact (NormedSpace.map_exp L L.toAlgHom.toLinearMap.continuous_of_finiteDimensional _).symm
  have hR : exp (R G)=R (exp G) := by
    let +nondep : NormedAlgebra ℚ (Matrix B B ℂ) := .restrictScalars ℚ ℂ _
    let +nondep : NormedAlgebra ℚ (Matrix (A×B) (A×B) ℂ) := .restrictScalars ℚ ℂ _
    exact (NormedSpace.map_exp R R.toAlgHom.toLinearMap.continuous_of_finiteDimensional _).symm
  have hC : Commute (L F) (R G) := by
    change (F⊗ₖ(1:Matrix B B ℂ))*((1:Matrix A A ℂ)⊗ₖG)=
      ((1:Matrix A A ℂ)⊗ₖG)*(F⊗ₖ(1:Matrix B B ℂ))
    simp [←Matrix.mul_kronecker_mul]
  change exp (L F+R G)=_
  rw [Matrix.exp_add_of_commute _ _ hC,hL,hR]
  change (exp F⊗ₖ(1:Matrix B B ℂ))*((1:Matrix A A ℂ)⊗ₖexp G)=_
  rw [←Matrix.mul_kronecker_mul,mul_one,one_mul]

theorem disorderedProductBoltzmann_split {N : ℕ} (b : Boundary) (U : Finset (Site N)) (g : ℝ)
    (V : SpinCutMatrix (SpinOutside U)) :
    exteriorRegisterReindex (disorderedMeshRegister U)
      (gibbsWeight (hamiltonian N b 0 g+spinEmbedExterior U V)) =
      exp (disorderedMeshFlip (SpinOutside U) g-V)⊗ₖexp (disorderedMeshFlip U g) := by
  unfold gibbsWeight
  rw [exteriorRegisterReindex_exp,disorderedMeshPhysical_exponent]
  have hd : Matrix.blockDiagonal (disorderedMeshDiagonal b U 0 g V)=
      (disorderedMeshFlip (SpinOutside U) g-V)⊗ₖ(1:SpinCutMatrix U) := by
    ext x y
    by_cases h : x.2=y.2
    · simp [Matrix.blockDiagonal_apply,disorderedMeshDiagonal,Matrix.one_apply,h]
    · simp [Matrix.blockDiagonal_apply,h]
  rw [hd,disorderedExpTensorSum]

set_option maxHeartbeats 700000 in
theorem disorderedProductSegment_exact_expectation {N : ℕ} (b : Boundary)
    (U : Finset (Site N)) (g : ℝ) (V : SpinCutMatrix (SpinOutside U))
    (hv : V.IsHermitian) (O : SpinCutMatrix U) :
    let Q := hamiltonian N b 0 g+spinEmbedExterior U V
    let hQ := (hamiltonian_isHermitian N b 0 g).add (disorderedSpinEmbedExterior_hermitian U V hv)
    ((spinEmbedInterior U O)*(gibbsDensity Q hQ).matrix).trace =
      (O*(gibbsDensity (-disorderedMeshFlip U g) (disorderedGibbsFlip_hermitian U g).neg).matrix).trace := by
  intro Q hQ
  let F := disorderedMeshFlip (SpinOutside U) g-V
  let G := disorderedMeshFlip U g
  have hF : F.IsHermitian :=
    (disorderedGibbsFlip_hermitian (SpinOutside U) g).sub hv
  have hG : G.IsHermitian := disorderedGibbsFlip_hermitian U g
  have hFe : (exp F).trace=(partitionFunction (-F):ℂ) := by
    simpa only [gibbsWeight,neg_neg] using gibbsWeight_trace (-F) hF.neg
  have hGe : (exp G).trace=(partitionFunction (-G):ℂ) := by
    simpa only [gibbsWeight,neg_neg] using gibbsWeight_trace (-G) hG.neg
  let R := exteriorRegisterReindex (disorderedMeshRegister U)
  have hFact : R (gibbsWeight Q)=exp F⊗ₖexp G :=
    disorderedProductBoltzmann_split b U g V
  have hZ : partitionFunction Q=partitionFunction (-F)*partitionFunction (-G) := by
    unfold partitionFunction
    -- Switch only the outer partition function to the full register trace.
    change (gibbsWeight Q).trace.re=(partitionFunction (-F))*partitionFunction (-G)
    rw [←exteriorRegisterReindex_trace (disorderedMeshRegister U) (gibbsWeight Q),hFact,
      Matrix.trace_kronecker,hFe,hGe,←Complex.ofReal_mul,Complex.ofReal_re]
  have hO : R (spinEmbedInterior U O)=((1:SpinCutMatrix (SpinOutside U))⊗ₖO) :=
    disorderedRegister_reindex_interior U O
  have ht : ((spinEmbedInterior U O)*gibbsWeight Q).trace =
      (partitionFunction (-F):ℂ)*(O*exp G).trace := by
    rw [←exteriorRegisterReindex_trace (disorderedMeshRegister U),map_mul]
    change (R (spinEmbedInterior U O)*R (gibbsWeight Q)).trace=_
    rw [hO,hFact,←Matrix.mul_kronecker_mul,one_mul,Matrix.trace_kronecker,hFe]
  have hf : partitionFunction (-F)≠0 := (partitionFunction_pos _ hF.neg).ne'
  have hg : partitionFunction (-G)≠0 := (partitionFunction_pos _ hG.neg).ne'
  change ((spinEmbedInterior U O)*((partitionFunction Q)⁻¹ • gibbsWeight Q)).trace =
    (O*((partitionFunction (-G))⁻¹ • gibbsWeight (-G))).trace
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,hZ,ht]
  simp only [gibbsWeight,neg_neg,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul]
  have hfC : (partitionFunction (-F):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hf
  have hgC : (partitionFunction (-G):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hg
  field_simp [hfC,hgC]

theorem disorderedProductSegment_no_influence {N : ℕ} (b : Boundary)
    (U : Finset (Site N)) (g : ℝ) (V₁ V₂ : SpinCutMatrix (SpinOutside U))
    (h₁ : V₁.IsHermitian) (h₂ : V₂.IsHermitian) (X : SpinCutMatrix (Site N))
    (hX : X∈spinCutAlgebra (U:Set (Site N))) :
    let Q₁ := hamiltonian N b 0 g+spinEmbedExterior U V₁
    let Q₂ := hamiltonian N b 0 g+spinEmbedExterior U V₂
    let ρ₁ := gibbsDensity Q₁ ((hamiltonian_isHermitian N b 0 g).add
      (disorderedSpinEmbedExterior_hermitian U V₁ h₁))
    let ρ₂ := gibbsDensity Q₂ ((hamiltonian_isHermitian N b 0 g).add
      (disorderedSpinEmbedExterior_hermitian U V₂ h₂))
    (X*(ρ₁.matrix-ρ₂.matrix)).trace=0 := by
  intro Q₁ Q₂ ρ₁ ρ₂
  rw [←spinEmbedInterior_range] at hX
  obtain ⟨O,hO⟩ := hX
  subst X
  rw [mul_sub,Matrix.trace_sub]
  apply sub_eq_zero.mpr
  exact (disorderedProductSegment_exact_expectation b U g V₁ h₁ O).trans
    (disorderedProductSegment_exact_expectation b U g V₂ h₂ O).symm

end TFIMCKG
