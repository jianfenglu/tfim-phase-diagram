module
public import TFIMCKG.PhysicalPairedTensor
public import TFIMCKG.TransportPairedMoment

/-! The localized HS endpoint definition supplies the literal
operator-column moment on the paired qubit register. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ} {κ : Type*} [Fintype κ]

private theorem vec_hsq {n : Type*} [Fintype n] (Y : Matrix n n ℂ) :
    ‖gaussianVectorizeEquiv n Y‖^2=entropyTransportHSquared Y := by
  rw [gaussianVectorize_norm_sq,entropyTransportHSquared,trace_conjTranspose_mul_eq_gaussianHSNormSq,Complex.ofReal_re]

private theorem pairedPhysicalNorm_bound
    (B : κ→Module.End ℂ (EuclideanSpace ℂ (SpinConfig (Site L)×SpinConfig (Site L)))) (c : ℝ) (hc : 0≤c)
    (h : ∀Y,∑j,‖B j (gaussianVectorizeEquiv (SpinConfig (Site L)) Y)‖^2≤c^2*entropyTransportHSquared Y) :
    ‖regionalKrausColumn (fun j=>pairedPhysicalMatrix (B j))‖≤c := by
  let n := SpinConfig (Site L)
  let K (j : κ) : Matrix (n×n) (n×n) ℂ := Matrix.toEuclideanLin.symm (B j)
  let T := (regionalMatrixReindex (physicalDoubledRegister (Site L))).symm
  change ‖regionalKrausColumn (fun j=>T (K j))‖≤c
  rw [transportColumn_norm]
  apply (excitationColumnMass_le_iff_opNorm K c hc).mp
  intro z
  obtain ⟨Y,he⟩ := (gaussianVectorizeEquiv n).surjective (WithLp.toLp 2 z)
  have hh := h Y
  rw [←vec_hsq,he] at hh
  have hv (j : κ) : B j (WithLp.toLp 2 z)=WithLp.toLp 2 ((K j).mulVec z) := by
    change B j (WithLp.toLp 2 z)=(Matrix.toEuclideanLin (K j)) (WithLp.toLp 2 z)
    exact congrArg (fun f : Module.End ℂ (EuclideanSpace ℂ (n×n)) => f (WithLp.toLp 2 z)) (Matrix.toEuclideanLin.apply_symm_apply (B j)).symm
  simp only [hv,EuclideanSpace.norm_sq_eq] at hh
  exact hh

/-- A bound in the actual project endpoint definition, at p=4, gives
strictly local paired-spin approximants with joint-source bounded norm 4Z
and error 2Z/(1+r)^4. This dispenses with any independent input moment
for applying the product-number lemma. -/
theorem paired_moment_of_physical_endpoint (b : Boundary) (x : Site L) (K g : ℝ) (skew : Bool)
    (A : κ→SpinCutMatrix (Site L)) {Z t : ℝ} (hZ : 0≤Z)
    (he : regionalEntropyHSBound b x K g 4 skew A Z t) :
    let H := hamiltonian_isHermitian L b K g
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) H
    let B j := excitationPhysicalAction R (entropyModularFilter H (A j) t)
    ∀ w : ℕ,∃ P : κ→SpinCutMatrix (Site L×Bool),
      (∀j,P j∈spinCutAlgebra (excitationPairedSet (spinLightConeBall b x w) : Set (Site L×Bool))) ∧
      ‖regionalKrausColumn P‖≤4*Z ∧
      ‖regionalKrausColumn (fun j=>pairedPhysicalMatrix (B j)-P j)‖≤2*Z/(1+(w:ℝ))^4 := by
  intro H R B w
  let F j := entropyModularFilter H (A j) t
  obtain ⟨hglob,hcuts⟩ := he
  obtain ⟨Q,hQ,hE⟩ := hcuts w
  let G j := physicalSignedMap skew (Q j)
  let q : ℝ := (1+(w:ℝ))^4
  have hq : 0<q := by dsimp [q];positivity
  have hq1 : 1≤q := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) w])
  have hglobal : ‖regionalKrausColumn (fun j=>pairedPhysicalMatrix (B j))‖≤2*Z := by
    apply pairedPhysicalNorm_bound _ _ (by positivity);intro Y
    simp only [B,excitationPhysicalAction_vec,vec_hsq]
    exact (hglob Y).trans_eq (by ring)
  have hfront : ‖regionalKrausColumn (fun j=>pairedPhysicalMatrix (B j-G j))‖≤(2*Z)/q := by
    apply pairedPhysicalNorm_bound _ _ (by positivity);intro Y
    have e (j : κ) : ‖(B j-G j) (gaussianVectorizeEquiv _ Y)‖^2=
        entropyTransportHSquared (partnerSignedAction skew (Q j) Y-entropyWeightedComm R (F j) Y) := by
      rw [LinearMap.sub_apply,norm_sub_rev]
      change ‖physicalSignedMap skew (Q j) (gaussianVectorizeEquiv _ Y) - excitationPhysicalAction R (F j) (gaussianVectorizeEquiv _ Y)‖^2=_
      rw [physicalSignedMap_vec,excitationPhysicalAction_vec,←map_sub,vec_hsq]
    simp_rw [e]
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hq)]
    have hh := hE Y
    change (1+(w:ℝ))^(2*4)*(∑j,entropyTransportHSquared (partnerSignedAction skew (Q j) Y-entropyWeightedComm R (F j) Y))≤_ at hh
    calc
      _ = (1+(w:ℝ))^(2*4)*(∑j,entropyTransportHSquared (partnerSignedAction skew (Q j) Y-entropyWeightedComm R (F j) Y)) := by dsimp only [q];ring
      _ ≤ _ := hh.trans_eq (by ring)
  have heq (j : κ) : pairedPhysicalMatrix (B j-G j)=pairedPhysicalMatrix (B j)-pairedPhysicalMatrix (G j) := by
    simp only [pairedPhysicalMatrix,map_sub]
  simp_rw [heq] at hfront
  refine ⟨fun j=>pairedPhysicalMatrix (G j),fun j=>physicalSignedMap_local _ skew (hQ j),?_,hfront⟩
  have hdiff : regionalKrausColumn (fun j=>pairedPhysicalMatrix (G j))=
      regionalKrausColumn (fun j=>pairedPhysicalMatrix (B j))-
        regionalKrausColumn (fun j=>pairedPhysicalMatrix (B j)-pairedPhysicalMatrix (G j)) := by
    ext ⟨j,i⟩ k;simp [regionalKrausColumn]
  rw [hdiff]
  apply (norm_sub_le _ _).trans
  have hval : 2*Z/q≤2*Z := (div_le_self (by positivity) hq1)
  exact (add_le_add hglobal (hfront.trans hval)).trans_eq (by ring)

end TFIMCKG
