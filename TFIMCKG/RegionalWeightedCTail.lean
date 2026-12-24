module
public import TFIMCKG.RegionalPartnerColumns

/-! Collective H–S locality of the true Appendix A weighted C commutators. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Matrix.Norms.L2Operator CStarAlgebra MatrixOrder ComplexOrder Kronecker
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

omit [DecidableEq n] in
private theorem chs_nonneg (Y : Matrix n n ℂ) : 0 ≤ entropyTransportHSquared Y :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1

omit [DecidableEq n] in
private theorem chs_adj (Y : Matrix n n ℂ) : entropyTransportHSquared Yᴴ=entropyTransportHSquared Y := by
  simp only [entropyTransportHSquared,Matrix.conjTranspose_conjTranspose]; rw [Matrix.trace_mul_comm]

omit [DecidableEq n] in
private theorem chs_add (U V : Matrix n n ℂ) : entropyTransportHSquared (U+V) ≤
    2*entropyTransportHSquared U+2*entropyTransportHSquared V := by
  have h : entropyTransportHSquared (U+V)+entropyTransportHSquared (U-V) =
      2*entropyTransportHSquared U+2*entropyTransportHSquared V := by
    simp only [entropyTransportHSquared,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.trace_sub,Matrix.trace_add,
      Complex.add_re,Complex.sub_re]; ring
  linarith [chs_nonneg (U-V)]

/-- The right coefficient of a dressed anti-Hermitian partner has the negative
sign relative to the adjoint of the left coefficient. Both endpoints are
controlled by the same physical column, on all Hilbert–Schmidt inputs. -/
theorem regionalHS_anticommutator_column (A : ι→Matrix n n ℂ) (Y : Matrix n n ℂ) :
    (∑ j,entropyTransportHSquared (A j*Y+Y*(A j)ᴴ)) ≤ 4*‖regionalKrausColumn A‖^2*entropyTransportHSquared Y := by
  have hl := regionalHS_left_column A Y
  have hr : (∑ j, entropyTransportHSquared (Y*(A j)ᴴ)) ≤ ‖regionalKrausColumn A‖^2*entropyTransportHSquared Y := by
    have hh (j : ι) : entropyTransportHSquared (Y*(A j)ᴴ) = entropyTransportHSquared (A j * Yᴴ) := by
      rw [← chs_adj (Y*(A j)ᴴ),Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simpa only [hh,chs_adj] using regionalHS_left_column A Yᴴ
  calc
    _ ≤ ∑ j,(2*entropyTransportHSquared (A j*Y)+2*entropyTransportHSquared (Y*(A j)ᴴ)) :=
      Finset.sum_le_sum fun j _ => chs_add _ _
    _ ≤ _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]; linarith

private theorem cpInvHermitian (R : (Matrix n n ℂ)ˣ) (hR : ((R : Matrix n n ℂ)).IsHermitian) :
    (↑R⁻¹ : Matrix n n ℂ).IsHermitian := by
  let r : Matrix n n ℂ := R
  let s : Matrix n n ℂ := ↑R⁻¹
  have hsr : s*r=1 := R.inv_val
  have hh := congrArg Matrix.conjTranspose hsr
  change (s*r)ᴴ = (1 : Matrix n n ℂ)ᴴ at hh
  rw [Matrix.conjTranspose_mul,hR.eq,Matrix.conjTranspose_one] at hh
  change sᴴ = s
  calc
    sᴴ=s*(r*sᴴ) := by rw [← mul_assoc,hsr,one_mul]
    _ = s := by rw [hh,mul_one]

theorem entropyPartnerFilter_isHermitian {Q O : Matrix n n ℂ} (H : Q.IsHermitian) (hO : O.IsHermitian) :
    (bohrMultiplier H gaussianParentBohrTimeMultiplier O).IsHermitian := by
  change (bohrMultiplier H gaussianParentBohrTimeMultiplier O)ᴴ=_
  rw [bohrMultiplier_conjTranspose,hO.eq]
  congr 1
  funext z
  simp only [gaussianParentBohrTimeMultiplier_eq,neg_div,Real.cosh_neg,Complex.star_def,
    map_inv₀,map_mul,map_ofNat,Complex.conj_ofReal]

private theorem cWeightedAction (R : (Matrix n n ℂ)ˣ) (hR : (R : Matrix n n ℂ).IsHermitian)
    (B Y : Matrix n n ℂ) (hB : Bᴴ = -B) :
    entropyWeightedComm R B Y=(entropyKrausConjugate R B)*Y + Y*(entropyKrausConjugate R B)ᴴ := by
  unfold entropyWeightedComm entropyKrausConjugate
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hR.eq,(cpInvHermitian R hR).eq,hB]
  simp only [Matrix.mul_neg,Matrix.neg_mul,sub_eq_add_neg,mul_assoc]

set_option maxHeartbeats 1000000 in
/-- The (canonical) C half of Lemma 7.2 for every Hermitian source with a
physical local dressed approximation. The target is the genuine weighted
commutator acting on all HS inputs, not only its left factor. -/
theorem tfimRegional_weightedC_HS_of_source_cut (K g : ℝ) :
    ∃ θ C : ℝ, 0<θ ∧ θ≤1 ∧ 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L))
      (r : ℕ), 0<r → (∀ x∈B, spinLightConeBall b x r ⊆ S) → ∀ (t : ℝ) (ht : 0≤t),
    let Φ := tfimRegionalSemigroupCP L b K g B t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let H := hamiltonian_isHermitian L b K g
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) H
    let E := regionalMatrixReindex (spinRegisterSplit S)
    let δ := Real.sqrt (2*(t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))))
    ∀ (O V : SpinCutMatrix (Site L)) (η : ℝ), O.IsHermitian → V∈spinCutAlgebra (S : Set _) →
      ‖entropyPartnerLeftSource H O-V‖ ≤ η →
    ∃ D : (SpinConfig (Site L) × SpinConfig (Site L)) × Bool → SpinCutMatrix S,
    ∀ Y : SpinCutMatrix (Site L),
      ∑ j,entropyTransportHSquared (entropyWeightedComm R
        (entropyTransportPartner (bohrMultiplier H gaussianParentBohrTimeMultiplier O) (entropyHermitianKrausList R Γ j)) Y -
        (let P := E.symm (D j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))); P*Y+Y*Pᴴ)) ≤
          4*(η+‖V‖*δ)^2*entropyTransportHSquared Y := by
  obtain ⟨θ,C,hθ,hle,hC,H₀⟩ := tfimRegional_partner_column_of_source_cut K g
  refine ⟨θ,C,hθ,hle,hC,?_⟩
  intro L b B S r hr hs t ht Φ Γ H R E δ O V η hO hV herr
  obtain ⟨D,hD⟩ := H₀ L b B S r hr hs t ht O V η hV herr
  refine ⟨D,?_⟩
  let m := bohrMultiplier H gaussianParentBohrTimeMultiplier O
  let T j := entropyTransportPartner m (entropyHermitianKrausList R Γ j)
  let P j := E.symm (D j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))
  let W j := entropyKrausConjugate R (T j)-P j
  have hR : (R : SpinCutMatrix (Site L)).IsHermitian := by
    change (entropyGibbsFourthUnit _ H : SpinCutMatrix (Site L)).IsHermitian
    rw [entropyGibbsFourthUnit_val]; exact (gibbsFourthRoot_posDef _ _).isHermitian
  have hm := entropyPartnerFilter_isHermitian H hO
  have hT j : (T j)ᴴ=-(T j) := entropyTransportPartner_conjTranspose hm (entropyHermitianKrausList_isHermitian R Γ j)
  intro Y
  have he j : entropyWeightedComm R (T j) Y-(P j*Y+Y*(P j)ᴴ)=W j*Y+Y*(W j)ᴴ := by
    rw [cWeightedAction R hR _ _ (hT j)]
    simp only [W,Matrix.sub_mul,Matrix.mul_sub,Matrix.conjTranspose_sub]; abel
  change (∑ j,entropyTransportHSquared (entropyWeightedComm R (T j) Y-(P j*Y+Y*(P j)ᴴ))) ≤ _
  simp_rw [he]
  apply (regionalHS_anticommutator_column W Y).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg (regionalKrausColumn W)) hD 2) (by norm_num)) (chs_nonneg _)

end TFIMCKG
