module
public import TFIMCKG.RegionalWeightedHSTail
public import TFIMCKG.TFIMPartnerSourceCut

/-! Locality for the left-dressed anti-Hermitian partner column. The source
and the normalized collective Kraus column may be approximated independently. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker CStarAlgebra MatrixOrder ComplexOrder
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

private def cpAmplify : Matrix n n ℂ →⋆ₐ[ℂ] Matrix (ι×n) (ι×n) ℂ where
  toFun A := (1 : Matrix ι ι ℂ) ⊗ₖ A
  map_add' _ _ := Matrix.kronecker_add _ _ _
  map_zero' := by ext i j; simp [Matrix.kroneckerMap]
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]
  commutes' z := by
    change (1 : Matrix ι ι ℂ) ⊗ₖ (algebraMap ℂ (Matrix n n ℂ) z) = _
    rw [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul, Matrix.one_kronecker_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' A := by simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker]

/-- The half commutator has collective column operator norm at most the
product of the physical norm of the first operator and the stacked norm of
the second family, independent of the Kraus rank. -/
theorem regional_partner_column_le (m : Matrix n n ℂ) (H : ι → Matrix n n ℂ) :
    ‖regionalKrausColumn (fun j => entropyTransportPartner m (H j))‖ ≤ ‖m‖*‖regionalKrausColumn H‖ := by
  let P : Matrix (ι×n) (ι×n) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ m
  let W := regionalKrausColumn H
  have hp : ‖P‖ ≤ ‖m‖ := NonUnitalStarAlgHom.norm_apply_le (cpAmplify (ι:=ι)) m
  have hl : regionalKrausColumn (fun j => m * H j) = P*W := by
    ext ⟨a,i⟩ j
    simp [P,W,regionalKrausColumn,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.one_apply,ite_mul,Finset.sum_ite_irrel]
  have hr : regionalKrausColumn (fun j => H j * m) = W*m := rfl
  have he : regionalKrausColumn (fun j => entropyTransportPartner m (H j)) =
      (1/2:ℂ) • (regionalKrausColumn (fun j => m*H j) - regionalKrausColumn (fun j => H j*m)) := rfl
  rw [he,hl,hr,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have hb := (norm_sub_le (P*W) (W*m)).trans (add_le_add
    ((Matrix.l2_opNorm_mul P W).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (Matrix.l2_opNorm_mul W m))
  change 1/2*‖P*W-W*m‖ ≤ ‖m‖*‖W‖
  nlinarith

theorem regional_partner_column_error (m m' : Matrix n n ℂ) (h P : ι → Matrix n n ℂ) :
    ‖regionalKrausColumn (fun j => entropyTransportPartner m (h j)-entropyTransportPartner m' (P j))‖ ≤
      ‖m-m'‖*‖regionalKrausColumn h‖+‖m'‖*‖regionalKrausColumn (fun j => h j-P j)‖ := by
  have hd (j : ι) : entropyTransportPartner m (h j)-entropyTransportPartner m' (P j) =
      entropyTransportPartner (m-m') (h j)+entropyTransportPartner m' (h j-P j) := by
    simp only [entropyTransportPartner,Matrix.mul_sub,Matrix.sub_mul,smul_sub]; abel
  simp_rw [hd]
  change ‖regionalKrausColumn (fun j => entropyTransportPartner (m-m') (h j))+
    regionalKrausColumn (fun j => entropyTransportPartner m' (h j-P j))‖ ≤ _
  exact (norm_add_le _ _).trans (add_le_add (regional_partner_column_le _ _) (regional_partner_column_le _ _))

/-- Physical Gibbs dressing is multiplicative; the actual transport partner
has the half commutator of the two individually dressed inputs as its left
coefficient. -/
theorem entropyKrausConjugate_partner (R : (Matrix n n ℂ)ˣ) (m H : Matrix n n ℂ) :
    entropyKrausConjugate R (entropyTransportPartner m H) =
      entropyTransportPartner (entropyKrausConjugate R m) (entropyKrausConjugate R H) := by
  let r : Matrix n n ℂ := R
  let s : Matrix n n ℂ := ↑R⁻¹
  have hr : s*r=1 := R.inv_val
  change r*((1/2:ℂ) • (m*H-H*m))*s=(1/2:ℂ) • ((r*m*s)*(r*H*s)-(r*H*s)*(r*m*s))
  rw [Matrix.mul_smul,smul_mul_assoc]
  congr 1
  simp only [Matrix.mul_sub,Matrix.sub_mul,mul_assoc]
  simp only [← mul_assoc s r,hr,one_mul]

omit [DecidableEq ι] in
/-- Exact unit normalization of the physical regional sampler's dressed H column. -/
theorem regional_dressed_column_norm [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ j,(p j).IsHermitian) (t : ℝ) (ht : 0≤t) :
    let Φ := gaussianRegionalSemigroupCP H p hp t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let R := entropyGibbsFourthUnit Q H
    ‖regionalKrausColumn (fun j => entropyKrausConjugate R (entropyHermitianKrausList R Γ j))‖ = 1 := by
  intro Φ Γ R
  have hr : (R : Matrix n n ℂ).IsHermitian := by
    rw [show (R : Matrix n n ℂ)=gibbsFourthRoot Q H from entropyGibbsFourthUnit_val _ _]
    exact (gibbsFourthRoot_posDef Q H).isHermitian
  have hΓ := entropyCanonicalKraus_of_unital_cp Φ (gaussianRegionalSemigroupCP_unital H p hp t ht)
  have id (X Y : Matrix n n ℂ) : entropyKrausKMS ((R*R : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) X Y = kmsPairing Q H X Y := by
    rw [entropyKrausKMS,Units.val_mul,entropyGibbsFourthUnit_val,gibbsFourthRoot_mul_self]; rfl
  have hk (X Y) : entropyKrausKMS ((R*R : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) X (entropyKrausChannel Γ Y) =
      entropyKrausKMS ((R*R : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) (entropyKrausChannel Γ X) Y := by
    rw [id,id,← hΓ.1,← hΓ.1]; exact gaussianRegionalSemigroupCP_kms H p hp t ht X Y
  let A j := entropyKrausConjugate R (entropyHermitianKrausList R Γ j)
  have hA : (∑ j, (A j)ᴴ*A j) = 1 := entropyHermitianKrausList_dressed_complete R hr Γ hk hΓ.2
  have h : (regionalKrausColumn A)ᴴ * regionalKrausColumn A = ∑ j, (A j)ᴴ*A j := by
    ext i j; simp [regionalKrausColumn,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply]
  have h2 : ‖regionalKrausColumn A‖*‖regionalKrausColumn A‖=1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,h,hA,norm_one]
  change ‖regionalKrausColumn A‖=1
  nlinarith [norm_nonneg (regionalKrausColumn A)]

/-- Every member of the concrete spin algebra is exactly an interior tensor
matrix in the original computational basis. -/
theorem spinInterior_eq_tensor_one {s : Type*} [Fintype s] [DecidableEq s] (S : Finset s)
    (A : SpinCutMatrix s) (hA : A ∈ spinCutAlgebra (S : Set s)) :
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ∃ D : SpinCutMatrix S, A=E.symm (D ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) := by
  intro E
  have hc (u : ↥(unitary (SpinCutMatrix (SpinOutside S)))) :
      Commute (E A) ((1 : SpinCutMatrix S) ⊗ₖ (u : SpinCutMatrix (SpinOutside S))) := by
    let V := (1 : SpinCutMatrix S) ⊗ₖ (u : SpinCutMatrix (SpinOutside S))
    have hv : E.symm V ∈ spinCutAlgebra ((↑S : Set s)ᶜ) := spinEmbedExterior_mem S _
    have hd : Disjoint (S : Set s) (↑S : Set s)ᶜ := disjoint_compl_right
    have hh := (commute_of_spinCutAlgebra_disjoint hd hA hv).map E
    simpa only [E.apply_symm_apply] using hh
  obtain ⟨D,hD⟩ := regional_eq_tensor_one_of_commute_exterior (E A) hc
  exact ⟨D,(E.symm_apply_apply A).symm.trans (congrArg E.symm hD)⟩



private theorem cpInj_partner {i o : Type*} [Fintype i] [DecidableEq i] [Fintype o] [DecidableEq o]
    {k : Type*} [Fintype k] [DecidableEq k] (E : Matrix k k ℂ ≃⋆ₐ[ℂ] Matrix (i×o) (i×o) ℂ)
    (A D : Matrix i i ℂ) :
    E.symm ((entropyTransportPartner A D) ⊗ₖ (1 : Matrix o o ℂ)) =
      entropyTransportPartner (E.symm (A ⊗ₖ (1 : Matrix o o ℂ))) (E.symm (D ⊗ₖ (1 : Matrix o o ℂ))) := by
  have hsub (P T : Matrix i i ℂ) : (P-T) ⊗ₖ (1 : Matrix o o ℂ) = P ⊗ₖ 1 - T ⊗ₖ 1 := by
    ext j k; simp [Matrix.kroneckerMap,sub_mul]
  have hmul (P T : Matrix i i ℂ) : (P*T) ⊗ₖ (1 : Matrix o o ℂ) =
      (P ⊗ₖ (1 : Matrix o o ℂ))*(T ⊗ₖ (1 : Matrix o o ℂ)) := by rw [← Matrix.mul_kronecker_mul,one_mul]
  rw [entropyTransportPartner,Matrix.smul_kronecker,hsub,hmul,hmul,map_smul,map_sub,map_mul,map_mul,entropyTransportPartner]

/-- For every undressed source O, a strict local approximation of its
left-dressed m_L with error η entails a strict interior approximation of the
entire actual C column. Neither the Kraus count nor the total volume appears.
This interface also works for quasi-local sources. -/
theorem tfimRegional_partner_column_of_source_cut (K g : ℝ) :
    ∃ θ C : ℝ, 0<θ ∧ θ≤1 ∧ 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L))
      (r : ℕ), 0<r → (∀ x∈B, spinLightConeBall b x r ⊆ S) → ∀ (t : ℝ) (ht : 0≤t),
    let Φ := tfimRegionalSemigroupCP L b K g B t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let hQ := hamiltonian_isHermitian L b K g
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) hQ
    let E := regionalMatrixReindex (spinRegisterSplit S)
    let δ := Real.sqrt (2*(t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))))
    ∀ (O V : SpinCutMatrix (Site L)) (η : ℝ), V ∈ spinCutAlgebra (S : Set _) →
      ‖entropyPartnerLeftSource hQ O-V‖ ≤ η →
    ∃ D : (SpinConfig (Site L) × SpinConfig (Site L)) × Bool → SpinCutMatrix S,
      ‖regionalKrausColumn (fun j => entropyKrausConjugate R
         (entropyTransportPartner (bohrMultiplier hQ gaussianParentBohrTimeMultiplier O)
           (entropyHermitianKrausList R Γ j)) -
         E.symm (D j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))))‖ ≤ η + ‖V‖*δ := by
  obtain ⟨θ,C,hθ,hle,hC,H⟩ := tfimRegional_localized_dressed_column K g
  refine ⟨θ,C,hθ,hle,hC,?_⟩
  intro L b B S r hr hs t ht Φ Γ hQ R E δ O V η hV herr
  let h j := entropyKrausConjugate R (entropyHermitianKrausList R Γ j)
  let inj (P : SpinCutMatrix S) := E.symm (P ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))
  obtain ⟨P,hP⟩ := H L b B S r hr hs t ht
  obtain ⟨V₀,hV₀⟩ := spinInterior_eq_tensor_one S V hV
  let mL := entropyPartnerLeftSource hQ O
  have hh : ‖regionalKrausColumn h‖=1 := regional_dressed_column_norm hQ
    (fun j : B × Fin 3 => pauliProposals L (j.1.1,j.2)) (fun _ => pauliProposals_isHermitian L _) t ht
  have hc := regional_partner_column_error mL V h (fun j => inj (P j))
  rw [hh,mul_one] at hc
  refine ⟨fun j => entropyTransportPartner V₀ (P j),?_⟩
  have he j : inj (entropyTransportPartner V₀ (P j)) = entropyTransportPartner V (inj (P j)) := by
    change E.symm _ = entropyTransportPartner V (E.symm _)
    rw [cpInj_partner,← hV₀]
  change ‖regionalKrausColumn (fun j => entropyKrausConjugate R
    (entropyTransportPartner _ (entropyHermitianKrausList R Γ j)) - inj (entropyTransportPartner V₀ (P j)))‖ ≤ _
  simp_rw [he,entropyKrausConjugate_partner]
  exact hc.trans (add_le_add herr (mul_le_mul_of_nonneg_left hP (norm_nonneg _)))

end TFIMCKG
