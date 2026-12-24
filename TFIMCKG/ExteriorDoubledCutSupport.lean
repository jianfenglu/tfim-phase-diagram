module
public import TFIMCKG.ExteriorThermalSourceCompression
public import TFIMCKG.ExteriorCommonCollarCut
public import TFIMCKG.TransportGibbsScreenCut

/-! The locally truncated factors of the manuscript's dyadic transport
are supported on the actual paired-site algebra, not just small in norm. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev ExteriorSpinHilbert (ι : Type*) [Fintype ι] :=
    EuclideanSpace ℂ (SpinConfig ι×SpinConfig ι)

def exteriorDoubledLocalCLM (S : Set ι) (O : ExteriorSpinHilbert ι →L[ℂ] ExteriorSpinHilbert ι) : Prop :=
  ∃ G : Module.End ℂ (SpinCutMatrix ι), G∈spinDoubledAlgebra S ∧
    ∀ X, O (gaussianVectorizeEquiv _ X)=gaussianVectorizeEquiv _ (G X)

theorem exterior_doubled_local_clm_add {S : Set ι} {U V : ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι}
    (hU : exteriorDoubledLocalCLM S U) (hV : exteriorDoubledLocalCLM S V) :
    exteriorDoubledLocalCLM S (U+V) := by
  obtain ⟨A,hA,hU⟩ := hU
  obtain ⟨B,hB,hV⟩ := hV
  refine ⟨A+B,(spinDoubledAlgebra S).add_mem hA hB,?_⟩
  intro X
  change U (gaussianVectorizeEquiv _ X)+V (gaussianVectorizeEquiv _ X)=gaussianVectorizeEquiv _ (A X+B X)
  rw [hU,hV,map_add]

theorem exterior_doubled_local_clm_sub {S : Set ι} {U V : ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι}
    (hU : exteriorDoubledLocalCLM S U) (hV : exteriorDoubledLocalCLM S V) :
    exteriorDoubledLocalCLM S (U-V) := by
  obtain ⟨A,hA,hU⟩ := hU
  obtain ⟨B,hB,hV⟩ := hV
  refine ⟨A-B,(spinDoubledAlgebra S).sub_mem hA hB,?_⟩
  intro X
  change U (gaussianVectorizeEquiv _ X)-V (gaussianVectorizeEquiv _ X)=gaussianVectorizeEquiv _ (A X-B X)
  rw [hU,hV,map_sub]

theorem exterior_doubled_local_clm_mul {S : Set ι} {U V : ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι}
    (hU : exteriorDoubledLocalCLM S U) (hV : exteriorDoubledLocalCLM S V) :
    exteriorDoubledLocalCLM S (U*V) := by
  obtain ⟨A,hA,hU⟩ := hU
  obtain ⟨B,hB,hV⟩ := hV
  refine ⟨A*B,(spinDoubledAlgebra S).mul_mem hA hB,?_⟩
  intro X
  change U (V (gaussianVectorizeEquiv _ X))=gaussianVectorizeEquiv _ (A (B X))
  rw [hV,hU]

theorem exterior_doubled_local_clm_smul {S : Set ι} {U : ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι}
    (hU : exteriorDoubledLocalCLM S U) (c : ℂ) : exteriorDoubledLocalCLM S (c • U) := by
  obtain ⟨A,hA,hU⟩ := hU
  refine ⟨c • A,(spinDoubledAlgebra S).smul_mem hA c,?_⟩
  intro X
  change c • U (gaussianVectorizeEquiv _ X)=gaussianVectorizeEquiv _ (c • A X)
  rw [hU,map_smul]

theorem exterior_doubled_local_clm_one (S : Set ι) :
    exteriorDoubledLocalCLM S (1:ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι) :=
  ⟨1,(spinDoubledAlgebra S).one_mem,fun _=>rfl⟩

theorem exterior_multiplier_exact_paired_support {S : Set ι} {X : SpinCutMatrix ι}
    (hX : X∈spinCutAlgebra S) (left : Bool) :
    exteriorDoubledLocalCLM S (exteriorMultiplier left X) := by
  cases left
  · refine ⟨LinearMap.mulRight ℂ X,?_,fun Y=>?_⟩
    · intro E hE
      ext1 Y
      exact (hE X hX Y).2
    · rw [exteriorMultiplier_apply]
      rfl
  · refine ⟨LinearMap.mulLeft ℂ X,?_,fun Y=>?_⟩
    · intro E hE
      ext1 Y
      exact (hE X hX Y).1
    · rw [exteriorMultiplier_apply]
      rfl

theorem exterior_linear_local_exp {S : Set ι}
    (G : Module.End ℂ (SpinCutMatrix ι)) (hG : G∈spinDoubledAlgebra S) (t : ℝ) :
    (NormedSpace.exp (t • (LinearMap.toContinuousLinearMap G))).toLinearMap∈spinDoubledAlgebra S := by
  let T := SpinCutMatrix ι→L[ℂ]SpinCutMatrix ι
  let +nondep : NormedAlgebra ℚ T := .restrictScalars ℚ ℂ _
  intro E hE
  have hC : Commute (LinearMap.toContinuousLinearMap E) (LinearMap.toContinuousLinearMap G) := by
    ext1 Y
    exact LinearMap.congr_fun (hG E hE) Y
  have hD : Commute (LinearMap.toContinuousLinearMap E) (t • (LinearMap.toContinuousLinearMap G)) := by
    change Commute (LinearMap.toContinuousLinearMap E) ((t:ℂ) • (LinearMap.toContinuousLinearMap G))
    apply ContinuousLinearMap.ext
    intro Y
    change E ((t:ℂ) • G Y)=(t:ℂ) • G (E Y)
    rw [map_smul]
    exact congrArg (fun Z : SpinCutMatrix ι=>(t:ℂ) • Z) (LinearMap.congr_fun (hG E hE) Y)
  have h := hD.exp_right
  ext1 Y
  exact congrArg (fun Z : T=>Z Y) h.eq

theorem exterior_doubled_heat_local_of_supported {S : Set ι} {Q : SpinCutMatrix ι} (hQ : Q.IsHermitian)
    (hQS : Q∈spinCutAlgebra S) {j : Type*} [Fintype j]
    (p : j→SpinCutMatrix ι) (hp : ∀a,(p a).IsHermitian) (hps : ∀a,p a∈spinCutAlgebra S) (t : ℝ) :
    exteriorDoubledLocalCLM S (exteriorDoubledHeatEuclidean hQ p t) := by
  let G := gaussianDoubledGenerator hQ p
  have hGneg : -G∈spinDoubledAlgebra S := neg_gaussianDoubledGenerator_mem_local hQ hQS p hp hps
  have hG : G∈spinDoubledAlgebra S := by simpa using (spinDoubledAlgebra S).neg_mem hGneg
  refine ⟨(NormedSpace.exp (t • (LinearMap.toContinuousLinearMap G))).toLinearMap,
     exterior_linear_local_exp G hG t,?_⟩
  intro X
  exact exteriorDoubledHeatEuclidean_apply hQ p t X

set_option maxHeartbeats 1000000 in
theorem exterior_tfim_common_cut_heat_local (L : ℕ) (b : Boundary) (K g : ℝ)
    (B S : Finset (Site L)) (hBS : B⊆S) (t : ℝ) :
    exteriorDoubledLocalCLM (S:Set (Site L))
      (exteriorDoubledHeatEuclidean (isHermitian_spinInteriorHamiltonian (bonds L b) S K g)
        (exteriorTFIMRegionalProposal L B) t) := by
  let Q := spinInteriorHamiltonian (bonds L b) S K g
  let hQ : Q.IsHermitian := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
  let p := exteriorTFIMRegionalProposal L B
  have hp (a : B×Fin 3) : (p a).IsHermitian := pauliProposals_isHermitian L _
  have hps (a : B×Fin 3) : p a∈spinCutAlgebra (S:Set (Site L)) := by
    obtain ⟨x,k⟩ := a
    have hx := hBS x.2
    fin_cases k
    · exact pauliX_mem_spinCutAlgebra hx
    · exact pauliY_mem_spinCutAlgebra hx
    · exact pauliZ_mem_spinCutAlgebra hx
  change exteriorDoubledLocalCLM (S:Set (Site L)) (exteriorDoubledHeatEuclidean hQ p t)
  exact exterior_doubled_heat_local_of_supported hQ (spinInterior_mem _ _ _ _) p hp hps t

end TFIMCKG
