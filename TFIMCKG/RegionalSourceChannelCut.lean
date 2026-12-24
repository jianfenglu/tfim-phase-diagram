module
public import TFIMCKG.RegionalResidualProduct
public import TFIMCKG.TFIMRegionalColumns

/-! A strictly localized norm-contractive Kraus approximation of each physical
channel, with the natural leakage bound. This gives recursively localized
source residuals, rather than assuming their locality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator CStarAlgebra MatrixOrder ComplexOrder Kronecker BigOperators
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

private def cutAmplify : Matrix n n ℂ →⋆ₐ[ℂ] Matrix (ι×n) (ι×n) ℂ where
  toFun A := (1 : Matrix ι ι ℂ) ⊗ₖ A
  map_add' _ _ := Matrix.kronecker_add _ _ _
  map_zero' := by ext i j; simp [Matrix.kroneckerMap]
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]
  commutes' r := by
    change (1 : Matrix ι ι ℂ) ⊗ₖ (algebraMap ℂ (Matrix n n ℂ) r) = _
    rw [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul, Matrix.one_kronecker_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' A := by simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

omit [DecidableEq n] [DecidableEq ι] in
private theorem cutColGram (Γ : ι → Matrix n n ℂ) :
    (regionalKrausColumn Γ)ᴴ * regionalKrausColumn Γ = ∑ a, (Γ a)ᴴ * Γ a := by
  ext i j
  simp [regionalKrausColumn, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply]

omit [DecidableEq n] in
theorem regionalStinespring_eq (Γ : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    entropyKrausChannel Γ A = (regionalKrausColumn Γ)ᴴ *
      ((1 : Matrix ι ι ℂ) ⊗ₖ A) * regionalKrausColumn Γ := by
  ext i j
  simp [entropyKrausChannel, Matrix.sum_apply, Matrix.mul_apply, regionalKrausColumn,
    Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.kroneckerMap, Fintype.sum_prod_type,
    mul_ite, ite_mul, Finset.sum_ite_irrel, Finset.sum_mul]

theorem spinCutAdjoint_mem {S : Set ι} {A : SpinCutMatrix ι} (hA : A ∈ spinCutAlgebra S) :
    Aᴴ ∈ spinCutAlgebra S := by
  refine Algebra.adjoin_induction (p := fun X _ => Xᴴ ∈ spinCutAlgebra S) ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨i,hi,h|h⟩ <;> subst_vars
    · rw [pauliX_conjTranspose]; exact pauliX_mem_spinCutAlgebra hi
    · rw [pauliZ_conjTranspose]; exact pauliZ_mem_spinCutAlgebra hi
  · intro c
    rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    exact (spinCutAlgebra S).smul_mem (spinCutAlgebra S).one_mem _
  · intro X Y _ _ hX hY; rw [Matrix.conjTranspose_add]; exact (spinCutAlgebra S).add_mem hX hY
  · intro X Y _ _ hX hY; rw [Matrix.conjTranspose_mul]; exact (spinCutAlgebra S).mul_mem hY hX

theorem regionalStinespring_norm_le (Γ : ι→Matrix n n ℂ) (X : Matrix n n ℂ) :
    ‖entropyKrausChannel Γ X‖≤‖regionalKrausColumn Γ‖^2*‖X‖ := by
  let V := regionalKrausColumn Γ
  let Z := cutAmplify (ι:=ι) X
  have hz : ‖Z‖≤‖X‖ := NonUnitalStarAlgHom.norm_apply_le _ _
  rw [regionalStinespring_eq]
  calc
    _ ≤ (‖Vᴴ‖*‖Z‖)*‖V‖ := (Matrix.l2_opNorm_mul ..).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul ..) (norm_nonneg _))
    _ ≤ _ := by rw [Matrix.l2_opNorm_conjTranspose]; nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg ‖V‖)]

theorem regionalStinespring_diff (Γ Δ : ι→Matrix n n ℂ) (X : Matrix n n ℂ) :
    ‖entropyKrausChannel Γ X-entropyKrausChannel Δ X‖ ≤
      (‖regionalKrausColumn Γ‖+‖regionalKrausColumn Δ‖)*‖regionalKrausColumn Γ-regionalKrausColumn Δ‖*‖X‖ := by
  let V := regionalKrausColumn Γ
  let T := regionalKrausColumn Δ
  let Z := cutAmplify (ι:=ι) X
  have hz : ‖Z‖≤‖X‖ := NonUnitalStarAlgHom.norm_apply_le _ _
  rw [regionalStinespring_eq,regionalStinespring_eq]
  change ‖Vᴴ*Z*V-Tᴴ*Z*T‖≤_
  have h (A : Matrix (ι×n) n ℂ) (B : Matrix (ι×n) n ℂ) : ‖Aᴴ*Z*B‖≤‖A‖*‖X‖*‖B‖ := by
    apply (Matrix.l2_opNorm_mul ..).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [←Matrix.l2_opNorm_conjTranspose A]
    exact (Matrix.l2_opNorm_mul ..).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rw [show Vᴴ*Z*V-Tᴴ*Z*T=(V-T)ᴴ*Z*V+Tᴴ*Z*(V-T) by
    rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub]; abel]
  exact (norm_add_le ..).trans ((add_le_add (h (V-T) V) (h T (V-T))).trans_eq (by change _=(‖V‖+‖T‖)*‖V-T‖*‖X‖;ring))

omit [DecidableEq ι] in
/-- Local approximation of an isometric Kraus column can be chosen
contractive at cost at most 2 in the approximation error. -/
private theorem radial (Γ Δ : ι→Matrix n n ℂ) (δ : ℝ) (hΓ : ‖regionalKrausColumn Γ‖=1)
    (hΔ : ‖regionalKrausColumn Γ-regionalKrausColumn Δ‖≤δ) :
    let k : ℂ := ((1+δ)⁻¹ : ℝ)
    let T (j : ι) := k • Δ j
    ‖regionalKrausColumn T‖≤1 ∧ ‖regionalKrausColumn Γ-regionalKrausColumn T‖ ≤ 2*δ := by
  intro k T
  let P := regionalKrausColumn Δ
  have hδ : 0≤δ := (norm_nonneg _).trans hΔ
  have hd : 0<1+δ := by linarith
  have hp : ‖P‖≤1+δ := by
    have hh := norm_le_norm_add_norm_sub' P (regionalKrausColumn Γ)
    rw [hΓ,norm_sub_rev] at hh; exact hh.trans (add_le_add_right hΔ _)
  have hk : ‖k‖=(1+δ)⁻¹ := by simp only [k,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd.le)]
  have h₁ : regionalKrausColumn T=k • P := rfl
  have hdif : ‖P-k • P‖≤δ := by
    rw [show P-k • P=(1-k) • P by rw [sub_smul,one_smul],norm_smul]
    have hk' : ‖1-k‖=δ/(1+δ) := by
      have he : (1-k:ℂ)=((δ/(1+δ):ℝ):ℂ) := by
        dsimp only [k]; norm_cast; field_simp; ring
      rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hδ hd.le)]
    rw [hk']; exact (mul_le_mul_of_nonneg_left hp (div_nonneg hδ hd.le)).trans_eq (div_mul_cancel₀ _ hd.ne')
  constructor
  · rw [h₁,norm_smul,hk]; calc
      _ ≤ (1+δ)⁻¹*(1+δ) := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hd.le)
      _ = _ := inv_mul_cancel₀ hd.ne'
  · rw [h₁]
    exact (norm_sub_le_norm_sub_add_norm_sub _ P _).trans ((add_le_add hΔ hdif).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
/-- The localized map is an explicit finite Kraus sum with strictly interior
Kraus operators. It is contractive on all inputs and approximates the true
physical regional channel in induced operator norm. -/
theorem tfimRegional_contractive_channel_cut (K g : ℝ) :
    ∃ θ C : ℝ, 0<θ ∧ 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L))
      (r : ℕ), 0<r → (∀y∈B,spinLightConeBall b y r⊆S) → ∀ (t : ℝ) (ht : 0≤t),
    let Φ := tfimRegionalSemigroupCP L b K g B t ht
    let δ := Real.sqrt (2*(t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))))
    ∃ Δ : SpinConfig (Site L)×SpinConfig (Site L)→SpinCutMatrix (Site L),
      (∀i,Δ i∈spinCutAlgebra (S : Set (Site L))) ∧
      (∀X,‖entropyKrausChannel Δ X‖≤‖X‖) ∧
      (∀X, X∈spinCutAlgebra (S : Set (Site L)) → entropyKrausChannel Δ X∈spinCutAlgebra (S : Set (Site L))) ∧
      ∀X,‖Φ X-entropyKrausChannel Δ X‖≤4*δ*‖X‖ := by
  obtain ⟨θ,C,hθ,_,hC,h⟩ := tfimRegional_localized_dual_columns K g
  refine ⟨θ,C,hθ,hC,?_⟩
  intro L b B S r hr hs t ht Φ δ
  let Γ := entropyCanonicalKraus Φ.toLinearMap
  let p (i : B×Fin 3) := pauliProposals L (i.1.1,i.2)
  have hc := entropyCanonicalKraus_of_unital_cp Φ
    (gaussianRegionalSemigroupCP_unital (hamiltonian_isHermitian L b K g) p (fun _=>pauliProposals_isHermitian L _) t ht)
  have hΓ : ‖regionalKrausColumn Γ‖=1 := by
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self (regionalKrausColumn Γ)
    rw [cutColGram,hc.2,norm_one] at hsq
    nlinarith [norm_nonneg (regionalKrausColumn Γ)]
  obtain ⟨A,_,ha,_⟩ := h L b B S r hr hs t ht
  let P j := spinEmbedInterior S (A j)
  have herr : ‖regionalKrausColumn Γ-regionalKrausColumn P‖≤δ := ha
  let k : ℂ := ((1+δ)⁻¹:ℝ)
  let T j := k • P j
  obtain ⟨hT,hD⟩ := radial Γ P δ hΓ herr
  have ht₀ : ‖regionalKrausColumn T‖≤1 := hT
  have ht' (j) : T j∈spinCutAlgebra (S : Set (Site L)) :=
    (spinCutAlgebra _).smul_mem (spinEmbedInterior_mem S _) _
  have hδ := (norm_nonneg _).trans herr
  refine ⟨T,ht',?_,?_,?_⟩
  · intro X
    exact (regionalStinespring_norm_le T X).trans (mul_le_of_le_one_left (norm_nonneg _)
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) ht₀ 2))
  · intro X hX
    exact (spinCutAlgebra _).sum_mem fun j _ => (spinCutAlgebra _).mul_mem
      ((spinCutAlgebra _).mul_mem (spinCutAdjoint_mem (ht' j)) hX) (ht' j)
  · intro X
    rw [hc.1]
    apply (regionalStinespring_diff Γ T X).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change (‖regionalKrausColumn Γ‖+‖regionalKrausColumn T‖)*‖regionalKrausColumn Γ-regionalKrausColumn T‖≤_
    rw [hΓ]
    calc
      _ ≤ (1+1)*(2*δ) := mul_le_mul (add_le_add_right ht₀ 1) hD (norm_nonneg _) (by norm_num)
      _ = 4*δ := by ring

end TFIMCKG
