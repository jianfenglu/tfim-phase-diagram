module
public import TFIMCKG.DisorderedObservationMarginal
public import TFIMCKG.PhysicalSemigroupTraceDual
public import TFIMCKG.RegionalCutDimensions
public import TFIMCKG.ExteriorObservableAmplification
/-! The small-distance bound is exactly two. If the exterior register
has no sites, its Hamiltonian acts as a scalar and cancels exactly. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped Classical Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

variable {S : Type*} [Fintype S] [DecidableEq S]

def disorderedExteriorStarEmbedding (U : Finset S) :
    SpinCutMatrix (SpinOutside U) →⋆ₐ[ℂ] SpinCutMatrix S :=
  (exteriorRegisterReindex (spinRegisterSplit U).symm).toStarAlgHom.comp
    (exteriorFirstIdleEmbedding (a:=SpinConfig U) (n:=SpinConfig (SpinOutside U)))

theorem disorderedExteriorStarEmbedding_apply (U : Finset S)
    (V : SpinCutMatrix (SpinOutside U)) :
    disorderedExteriorStarEmbedding U V=spinEmbedExterior U V := by
  ext i j
  rw [spinEmbedExterior_entries]
  rfl

theorem disorderedInteriorStarEmbedding_apply (U : Finset S) (O : SpinCutMatrix U) :
    spinInteriorStarEmbedding U O=spinEmbedInterior U O := by
  ext i j
  rw [spinEmbedInterior_entries]
  rfl

theorem disorderedExteriorStarEmbedding_injective (U : Finset S) :
    Function.Injective (disorderedExteriorStarEmbedding U) :=
  (exteriorRegisterReindex (spinRegisterSplit U).symm).injective.comp
    exteriorFirstIdleEmbedding_injective

theorem disorderedSpinEmbedExterior_hermitian (U : Finset S)
    (V : SpinCutMatrix (SpinOutside U)) (hV : V.IsHermitian) : (spinEmbedExterior U V).IsHermitian := by
  rw [←disorderedExteriorStarEmbedding_apply]
  exact physicalEmbedding_hermitian (disorderedExteriorStarEmbedding U) hV

theorem disorderedNestedObservation_norm {N : ℕ} (U : Finset (Site N)) (P : Finset U)
    (O : SpinCutMatrix (SpinOutside P)) : ‖disorderedNestedObservation U P O‖=‖O‖ := by
  unfold disorderedNestedObservation
  rw [←disorderedInteriorStarEmbedding_apply,←disorderedExteriorStarEmbedding_apply,
    NonUnitalStarAlgHom.norm_map (spinInteriorStarEmbedding U) (spinInteriorStarEmbedding_injective U),
    NonUnitalStarAlgHom.norm_map (disorderedExteriorStarEmbedding P) (disorderedExteriorStarEmbedding_injective P)]

theorem disorderedPhysicalObservationMarginal_two {N : ℕ} (U : Finset (Site N))
    (P : Finset U) (ρ₁ ρ₂ : FaithfulDensityMatrix (SpinConfig (Site N))) :
    matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρ₁.matrix-ρ₂.matrix))≤2 := by
  apply disorderedPhysicalObservationMarginal_traceNorm _ _ _ _ (by norm_num)
  intro O hO
  let X := disorderedNestedObservation U P O
  have hX : ‖X‖≤1 := by simpa only [X,disorderedNestedObservation_norm] using hO
  have h (ρ : FaithfulDensityMatrix (SpinConfig (Site N))) : ‖(X*ρ.matrix).trace‖≤1 := by
    have hh := norm_trace_mul_le_opNorm_mul_traceNorm X ρ.matrix
    rw [matrixTraceNorm_posSemidef_one ρ.posDef.posSemidef ρ.trace_one,mul_one] at hh
    exact hh.trans hX
  change ‖(X*(ρ₁.matrix-ρ₂.matrix)).trace‖≤2
  rw [mul_sub,Matrix.trace_sub]
  exact (norm_sub_le _ _).trans (by linarith only [h ρ₁,h ρ₂])

theorem disorderedGibbsDensity_scalar {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (c : ℝ)
    (hQc : (Q+(c:ℂ)•(1:Matrix n n ℂ)).IsHermitian) :
    (gibbsDensity (Q+(c:ℂ)•(1:Matrix n n ℂ)) hQc).matrix=(gibbsDensity Q hQ).matrix := by
  have he : exp (-(Q+(c:ℂ)•(1:Matrix n n ℂ))) =
      ((Real.exp (-c):ℝ):ℂ) • exp (-Q) := by
    rw [neg_add_rev,←neg_smul]
    have hcomm : Commute (((-c:ℝ):ℂ)•(1:Matrix n n ℂ)) (-Q) := by
      rw [←Algebra.algebraMap_eq_smul_one]
      exact Algebra.commutes _ _
    push_cast at hcomm
    rw [Matrix.exp_add_of_commute _ _ hcomm]
    have hs : exp (((-c:ℝ):ℂ)•(1:Matrix n n ℂ)) =
        ((Real.exp (-c):ℝ):ℂ)•(1:Matrix n n ℂ) := by
      let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
      have hh := NormedSpace.algebraMap_exp_comm (𝕂:=ℂ) (𝔸:=Matrix n n ℂ) ((-c:ℝ):ℂ)
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one] at hh
      exact hh.symm.trans (by rw [←Complex.exp_eq_exp_ℂ,Complex.ofReal_exp])
    rw [←Complex.ofReal_neg,hs,Matrix.smul_mul,one_mul]
  have hW : gibbsWeight (Q+(c:ℂ)•(1:Matrix n n ℂ)) =
      ((Real.exp (-c):ℝ):ℂ) • gibbsWeight Q := he
  have hZ : partitionFunction (Q+(c:ℂ)•(1:Matrix n n ℂ)) =
      Real.exp (-c)*partitionFunction Q := by
    unfold partitionFunction
    rw [hW,Matrix.trace_smul]
    simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change gibbsState _ hQc=gibbsState Q hQ
  unfold gibbsState
  rw [hZ,hW]
  have hs : ((Real.exp (-c):ℝ):ℂ) • gibbsWeight Q=Real.exp (-c) • gibbsWeight Q := by
    ext i j
    simp [Matrix.smul_apply,Complex.real_smul]
  rw [hs,smul_smul]
  congr 1
  field_simp [(partitionFunction_pos Q hQ).ne',(Real.exp_ne_zero (-c))]

theorem disorderedExterior_scalar_of_noSites {N : ℕ} (U : Finset (Site N))
    (h : ∀ x : Site N,x∈U) (V : SpinCutMatrix (SpinOutside U)) (hV : V.IsHermitian) :
    ∃ c : ℝ, spinEmbedExterior U V=(c:ℂ)•(1:SpinCutMatrix (Site N)) := by
  let s : SpinConfig (SpinOutside U) := fun _=>false
  have hs (t : SpinConfig (SpinOutside U)) : t=s := by
    funext x
    exact False.elim (x.2 (h x.1))
  let z := V s s
  have hIm : z.im=0 := by
    have ht := congrArg (fun A : SpinCutMatrix (SpinOutside U)=> (A s s).im) hV.eq
    change (star z).im=z.im at ht
    simp only [Complex.star_def,Complex.conj_im] at ht
    linarith
  have hV' : V=(z.re:ℂ)•(1:SpinCutMatrix (SpinOutside U)) := by
    ext a b
    rw [hs a,hs b]
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    exact Complex.ext (by simp [z]) (by simpa only [Complex.ofReal_im] using hIm)
  refine ⟨z.re,?_⟩
  rw [hV',Algebra.smul_def,map_mul,map_one,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,mul_one]

end TFIMCKG
