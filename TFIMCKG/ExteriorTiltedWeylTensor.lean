module
public import TFIMCKG.ExteriorTiltedPhysicalGapNumber
public import TFIMCKG.RegionalHaarLocalization

/-! The normalized physical Weyl coordinates factor under the exact
spin split. Hence a doubled supported operator is a genuine tensor
operator in the very same excitation coordinates used for n_i. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator Kronecker
variable {s : Type*} [Fintype s] [DecidableEq s]

def exteriorTiltWeylMatrix (z : ExcConfig s) : SpinCutMatrix s :=
  let p := exteriorTiltProductLabel s z
  (exteriorTiltWeylScale s:ℂ) • exteriorWeyl p.1 p.2

theorem exterior_tilt_product_onb_matrix (z : ExcConfig s) :
    exteriorTiltProductONB s z=gaussianVectorizeEquiv _ (exteriorTiltWeylMatrix z) := by
  unfold exteriorTiltProductONB exteriorTiltWeylMatrix
  rw [OrthonormalBasis.reindex_apply,Equiv.symm_symm,exterior_tilt_weyl_onb_eval,
    exteriorTiltWeylVector,map_smul]

theorem exterior_tilt_weyl_raw_split (S : Finset s) (a b : SpinConfig s) :
    exteriorRegisterReindex (spinRegisterSplit S) (exteriorWeyl a b)=
      exteriorWeyl (spinRegisterSplit S a).1 (spinRegisterSplit S b).1 ⊗ₖ
        exteriorWeyl (spinRegisterSplit S a).2 (spinRegisterSplit S b).2 := by
  let E := spinRegisterSplit S
  ext u v
  have hX (c : SpinConfig s) : E (exteriorSpinXor a c)=
      (exteriorSpinXor (E a).1 (E c).1,exteriorSpinXor (E a).2 (E c).2) := rfl
  have hB (c : SpinConfig s) : exteriorWalsh b c=
      exteriorWalsh (E b).1 (E c).1*exteriorWalsh (E b).2 (E c).2 := by
    let f (x : s) : ℂ := if b x then (spin (c x):ℂ) else 1
    change (∏ x : s,f x)=(∏ x : S,f x)*(∏ x : SpinOutside S,f x)
    rw [Finset.prod_coe_sort S f, ←Finset.prod_subtype Sᶜ
      (show ∀ x : s, x∈Sᶜ ↔ x∉S from fun _=>Finset.mem_compl) f,
      Finset.prod_mul_prod_compl]
  have hEq :
      E.symm u=exteriorSpinXor a (E.symm v)↔
      u.1=exteriorSpinXor (E a).1 v.1 ∧ u.2=exteriorSpinXor (E a).2 v.2 := by
    rw [←E.apply_eq_iff_eq,E.apply_symm_apply,hX,E.apply_symm_apply,Prod.ext_iff]
  rw [exteriorRegisterReindex_apply,Matrix.kronecker_apply]
  change (if E.symm u=exteriorSpinXor a (E.symm v) then exteriorWalsh b (E.symm v) else 0)=_
  rw [hB,E.apply_symm_apply]
  simp only [hEq,exteriorWeyl]
  by_cases h₁ : u.1=exteriorSpinXor (E a).1 v.1 <;>
    by_cases h₂ : u.2=exteriorSpinXor (E a).2 v.2 <;> simp [E,h₁,h₂] at *

theorem exterior_tilt_weyl_matrix_split {L : ℕ} (S : Finset (Site L)) (z : ExcConfig (Site L)) :
    exteriorRegisterReindex (spinRegisterSplit S) (exteriorTiltWeylMatrix z)=
      exteriorTiltWeylMatrix (excitationSplit S z).1 ⊗ₖ exteriorTiltWeylMatrix (excitationSplit S z).2 := by
  have hc : Fintype.card (SpinConfig (Site L))=
      Fintype.card (SpinConfig S)*Fintype.card (SpinConfig (SpinOutside S)) :=
    (Fintype.card_congr (spinRegisterSplit S)).trans (Fintype.card_prod ..)
  have hN : exteriorTiltWeylScale (Site L)=exteriorTiltWeylScale S*exteriorTiltWeylScale (SpinOutside S) := by
    unfold exteriorTiltWeylScale
    rw [hc,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),mul_inv_rev, mul_comm]
  unfold exteriorTiltWeylMatrix
  dsimp only
  rw [map_smul,exterior_tilt_weyl_raw_split,hN,Complex.ofReal_mul,
    Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
  rfl

private theorem tilt_hs_kronecker {i o : Type*} [Fintype i] [Fintype o]
    (P Q : Matrix i i ℂ) (X Y : Matrix o o ℂ) :
    gaussianHSPairing (P⊗ₖ X) (Q⊗ₖ Y)=gaussianHSPairing P Q*gaussianHSPairing X Y := by
  unfold gaussianHSPairing
  rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,Matrix.trace_kronecker]

set_option maxHeartbeats 2200000 in
theorem exterior_tilt_weyl_product_support {L : ℕ} (S : Finset (Site L))
    (A : ExteriorLROp (Site L)) (hA : exteriorDoubledLocalCLM (S:Set (Site L)) A) :
    let B := exteriorTiltProductONB (Site L)
    let W := B.repr.symm
    let C := (Matrix.toEuclideanCLM (𝕜:=ℂ)).symm
      (W.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv A)
    ∃ M : Matrix (ExcConfig S) (ExcConfig S) ℂ,
      C.submatrix (excitationSplit S).symm (excitationSplit S).symm=
        M⊗ₖ(1:Matrix (ExcConfig (SpinOutside S)) _ ℂ) := by
  intro B W C
  let E := spinRegisterSplit S
  let R := exteriorRegisterReindex E
  let T := (gaussianVectorizeEquiv (SpinConfig (Site L)))
  let G (Y : Matrix (SpinConfig S×SpinConfig (SpinOutside S)) (SpinConfig S×SpinConfig (SpinOutside S)) ℂ) :=
    R (T.symm (A (T (R.symm Y))))
  -- The same local CLM commutes with both physical multiplications by
  -- every exterior matrix, after exact reindexing.
  have hComm (Y : SpinCutMatrix (SpinOutside S)) (left : Bool) :
      Commute A (exteriorMultiplier left (spinEmbedExterior S Y)) :=
    exterior_lr_doubled_local_disjoint_commute disjoint_compl_right hA
      (exterior_multiplier_exact_paired_support (spinEmbedExterior_mem S Y) left)
  have hE (Y : SpinCutMatrix (SpinOutside S)) : R (spinEmbedExterior S Y)=
      (1:SpinCutMatrix S)⊗ₖY := by
    change exteriorRegisterReindex E (spinEmbedExterior S Y) = _
    ext x y
    rw [exteriorRegisterReindex_apply,spinEmbedExterior_entries]
    change ((1:SpinCutMatrix S)⊗ₖY) (E (E.symm x)) (E (E.symm y)) = _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hBimod (X : Matrix (SpinConfig S×SpinConfig (SpinOutside S))
      (SpinConfig S×SpinConfig (SpinOutside S)) ℂ)
      (Y : SpinCutMatrix (SpinOutside S)) (left : Bool) :
      G (if left then ((1:SpinCutMatrix S)⊗ₖY)*X else X*((1:SpinCutMatrix S)⊗ₖY))=
      if left then ((1:SpinCutMatrix S)⊗ₖY)*G X else G X*((1:SpinCutMatrix S)⊗ₖY) := by
    have hC := congrArg (fun B : ExteriorLROp (Site L)=>R (T.symm (B (T (R.symm X)))))
      (hComm Y left).eq
    change R (T.symm (A (exteriorMultiplier left (spinEmbedExterior S Y) (T (R.symm X))))) =
      R (T.symm (exteriorMultiplier left (spinEmbedExterior S Y) (A (T (R.symm X))))) at hC
    let Z := T.symm (A (T (R.symm X)))
    have hZ : T Z=A (T (R.symm X)) := T.apply_symm_apply _
    rw [←hZ,exteriorMultiplier_apply,exteriorMultiplier_apply,T.symm_apply_apply] at hC
    have hI : R.symm ((1:SpinCutMatrix S)⊗ₖY)=spinEmbedExterior S Y := by
      apply R.injective
      exact (R.apply_symm_apply _).trans (hE Y).symm
    have hLeft : R.symm (((1:SpinCutMatrix S)⊗ₖY)*X)=spinEmbedExterior S Y*R.symm X :=
      (map_mul R.symm _ _).trans (congrArg (fun M=>M*R.symm X) hI)
    have hRight : R.symm (X*((1:SpinCutMatrix S)⊗ₖY))=R.symm X*spinEmbedExterior S Y :=
      (map_mul R.symm _ _).trans (congrArg (fun M=>R.symm X*M) hI)
    cases left
    · simp only [Bool.false_eq_true,ite_false,T.symm_apply_apply,map_mul,hE] at hC
      simp only [Bool.false_eq_true,ite_false]
      unfold G
      rw [hRight]
      exact hC
    · simp only [ite_true,T.symm_apply_apply,map_mul,hE] at hC
      simp only [ite_true]
      unfold G
      rw [hLeft]
      exact hC
  have hTensor (P : SpinCutMatrix S) :
      ∃ Q : SpinCutMatrix S,∀Y : SpinCutMatrix (SpinOutside S),G (P⊗ₖY)=Q⊗ₖY := by
    let Iₒ : SpinCutMatrix (SpinOutside S) := 1
    have hc (Y : ↥(unitary (SpinCutMatrix (SpinOutside S)))) :
        Commute (G (P⊗ₖIₒ)) ((1:SpinCutMatrix S)⊗ₖ(Y:SpinCutMatrix (SpinOutside S))) := by
      have hl := hBimod (P⊗ₖIₒ) Y true
      have hr := hBimod (P⊗ₖIₒ) Y false
      simp only [ite_true,Bool.false_eq_true,ite_false,←Matrix.mul_kronecker_mul,one_mul,mul_one,Iₒ] at hl hr
      exact hr.symm.trans hl
    obtain ⟨Q,hQ⟩ := regional_eq_tensor_one_of_commute_exterior (G (P⊗ₖIₒ)) hc
    refine ⟨Q,fun Y=>?_⟩
    have h := hBimod (P⊗ₖIₒ) Y false
    simp only [Bool.false_eq_true,ite_false,←Matrix.mul_kronecker_mul,one_mul,mul_one,Iₒ] at h
    rw [h,hQ,←Matrix.mul_kronecker_mul,mul_one,one_mul]
  choose Aᵢ hAᵢ using fun (z : ExcConfig S)=>hTensor (exteriorTiltWeylMatrix z)
  refine ⟨fun u v=>gaussianHSPairing (exteriorTiltWeylMatrix u) (Aᵢ v),?_⟩
  ext u v
  let split := excitationSplit S
  let u' := split.symm u
  let v' := split.symm v
  have hEntry : C u' v'=inner ℂ (B u') (A (B v')) := by
    have hV := B.repr_symm_single v'
    have he : Matrix.toEuclideanCLM (𝕜:=ℂ) C=(W.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv A) :=
      (Matrix.toEuclideanCLM (𝕜:=ℂ)).apply_symm_apply _
    have h := congrFun (congrArg DFunLike.coe he) (EuclideanSpace.single v' (1:ℂ))
    have hv := congrArg (fun z : EuclideanSpace ℂ (ExcConfig (Site L))=>z u') h
    change (C.mulVec (WithLp.ofLp (EuclideanSpace.single v' (1:ℂ)))) u' =
      (B.repr (A (B.repr.symm (EuclideanSpace.single v' (1:ℂ))))) u' at hv
    simpa [EuclideanSpace.single,Matrix.mulVec_single,B.repr_apply_apply,hV] using hv
  change C u' v' = _
  rw [hEntry,exterior_tilt_product_onb_matrix,exterior_tilt_product_onb_matrix]
  have hIn :
      inner ℂ (T (exteriorTiltWeylMatrix u')) (A (T (exteriorTiltWeylMatrix v')))=
      gaussianHSPairing (R (exteriorTiltWeylMatrix u')) (G (R (exteriorTiltWeylMatrix v'))) := by
    let V := exteriorTiltVecReindex E
    rw [← V.inner_map_map,exterior_tilt_vec_reindex_apply]
    have hA := exterior_tilt_vec_reindex_apply E (T.symm (A (T (exteriorTiltWeylMatrix v'))))
    rw [T.apply_symm_apply] at hA
    rw [hA,gaussianVectorize_inner]
    unfold G
    rw [R.symm_apply_apply]
  rw [hIn,exterior_tilt_weyl_matrix_split,exterior_tilt_weyl_matrix_split]
  unfold u' v' split
  rw [(excitationSplit S).apply_symm_apply,(excitationSplit S).apply_symm_apply,hAᵢ,tilt_hs_kronecker]
  have ho : gaussianHSPairing (exteriorTiltWeylMatrix u.2) (exteriorTiltWeylMatrix v.2)=
      if u.2=v.2 then (1:ℂ) else 0 := by
    rw [←gaussianVectorize_inner,←exterior_tilt_product_onb_matrix,←exterior_tilt_product_onb_matrix]
    exact (orthonormal_iff_ite.mp (exteriorTiltProductONB _).orthonormal) _ _
  rw [ho]
  rfl

end TFIMCKG
