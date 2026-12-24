module
public import TFIMCKG.EntropyFlowUniformChannelCut
public import TFIMCKG.RegionalColumnMoment
import all TFIMCKG.RegionalDressedColumns
import all TFIMCKG.RegionalColumnMoment

/-! Uniform compact-box H Kraus localization and moments. The fixed exact region clock is the same as in Appendix A. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra BigOperators Kronecker

set_option maxHeartbeats 700000 in
theorem entropyFlow_uniform_regional_dressedH_cut (M : ℝ) (hM : 0≤M) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ C ∧ ∀ (K g : ℝ), max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L))
      (r : ℕ), 0 < r → (∀ x ∈ B, spinLightConeBall b x r ⊆ S) → ∀ (t : ℝ) (ht : 0 ≤ t),
    let Φ := tfimRegionalSemigroupCP L b K g B t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
    let E := regionalMatrixReindex (spinRegisterSplit S)
    let ε := t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))
    ∃ A : (SpinConfig (Site L) × SpinConfig (Site L)) × Bool → SpinCutMatrix S,
      ‖regionalKrausColumn (fun j => entropyKrausConjugate R (entropyHermitianKrausList R Γ j) -
         E.symm (A j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))))‖ ≤ Real.sqrt (2*ε) := by
  obtain ⟨θ,C,hθ,hle,hC,H⟩ := entropyFlow_uniform_localized_dual_columns M hM
  refine ⟨θ,C,hθ,hle,hC,?_⟩
  intro K g hKg L b B S r hr hs t ht
  obtain ⟨A,D,hA,hD⟩ := H K g hKg L b B S r hr hs t ht
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  let R := entropyGibbsFourthUnit Q hQ
  let Ω := (gibbsSqrt_posDef Q hQ).isUnit.unit
  let G := entropyCanonicalKraus (tfimRegionalSemigroupCP L b K g B t ht).toLinearMap
  let E := regionalMatrixReindex (spinRegisterSplit S)
  let inj (P : SpinCutMatrix S) := E.symm (P ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))
  have hΩ : R*R=Ω := by
    apply Units.ext
    calc
      (_ : SpinCutMatrix (Site L)) = gibbsFourthRoot Q hQ * gibbsFourthRoot Q hQ := by
        rw [Units.val_mul]; simp only [R,entropyGibbsFourthUnit_val]
      _ = gibbsSqrt Q hQ := gibbsFourthRoot_mul_self Q hQ
      _ = _ := (IsUnit.unit_spec _).symm
  have hR : ((R : SpinCutMatrix (Site L))).IsHermitian := by
    change ((entropyGibbsFourthUnit Q hQ : _) : SpinCutMatrix (Site L)).IsHermitian
    rw [entropyGibbsFourthUnit_val]; exact (gibbsFourthRoot_posDef Q hQ).isHermitian
  have hfix (P T : SpinCutMatrix S) (k : Bool) :
      inj (localizedKrausPair P T k) = localizedKrausPair (inj P) (inj T) k := by
    have hsub : (P-T) ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)) = P ⊗ₖ 1 - T ⊗ₖ 1 := by
      ext i j; simp [Matrix.kroneckerMap,sub_mul]
    cases k <;> simp only [inj,localizedKrausPair,ite_true, Bool.false_eq_true,ite_false,
      entropyKrausPlus,entropyKrausMinus,Matrix.smul_kronecker, Matrix.add_kronecker,
      hsub,map_add,map_sub,map_smul]
  refine ⟨fun j => localizedKrausPair (D j.1) (A j.1) j.2,?_⟩
  let D' a := entropyKrausDual Ω (G a) - inj (D a)
  let A' a := G a - inj (A a)
  have hh := dPair_column (A := D') (D := A') hD hA
  change ‖regionalKrausColumn (fun j => entropyKrausConjugate R (entropyHermitianKrausList R G j) -
    inj (localizedKrausPair (D j.1) (A j.1) j.2))‖ ≤ _
  simpa only [dConjugate_pair R hR,hΩ,hfix,dPair_sub,D',A'] using hh

set_option maxHeartbeats 700000 in
theorem entropyFlow_uniform_regional_H_moment (M : ℝ) (hM : 0≤M) (p : ℕ) :
    ∃ θ C : ℝ, 0<θ ∧ 0≤C ∧ ∀ (K g : ℝ), max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (x : Site L) (B : Finset (Site L))
      (s : ℕ), B⊆spinLightConeBall b x s → ∀ (t : ℝ) (ht : 0≤t),
      t*(B.card:ℝ)≤Real.exp (θ*(s:ℝ)) →
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
    PhysicalColumnMoment b x p (fun j=>entropyKrausConjugate R (tfimRegionalH L b K g B t ht j))
      ((1+4*((s:ℝ)+1))^p+C) := by
  obtain ⟨θ,C,hθ,_,hC,h⟩ := entropyFlow_uniform_regional_dressedH_cut M hM
  let a := θ/4
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨D,hD,hgeom⟩ := rcmPowerExp p a ha
  let V := Real.sqrt (2*C)
  have hV : 0≤V := Real.sqrt_nonneg _
  refine ⟨θ,V*D,hθ,mul_nonneg hV hD,?_⟩
  intro K g hKg L b x B s hB t ht hclock R
  let A j := entropyKrausConjugate R (tfimRegionalH L b K g B t ht j)
  have hA : ‖regionalKrausColumn A‖=1 := tfimRegional_dressedH_norm L b K g B t ht
  have hw : 1≤(1+4*((s:ℝ)+1))^p := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) s])
  constructor
  · rw [hA]; exact hw.trans (le_add_of_nonneg_right (mul_nonneg hV hD))
  · intro r
    let S := spinLightConeBall b x r
    by_cases hr : 4*(s+1)<r
    · have hs : ∀y∈B,spinLightConeBall b y (r-s)⊆S := fun _ hy=>spin_anchor_contains_subball b x s r (by omega) (hB hy)
      obtain ⟨P,hP⟩ := h K g hKg L b B S (r-s) (by omega) hs t ht
      let T j := spinEmbedInterior S (P j)
      refine ⟨T,fun j=>spinEmbedInterior_mem S (P j),?_⟩
      have he : ‖regionalKrausColumn (fun j=>T j-A j)‖≤V*Real.exp (-a*(r:ℝ)) :=
        (norm_sub_rev (regionalKrausColumn T) (regionalKrausColumn A)).le.trans (hP.trans (regional_sqrt_clock_tail hθ hC hr hclock))
      calc
        _ ≤ (1+(r:ℝ))^p*(V*Real.exp (-a*(r:ℝ))) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = V*((1+(r:ℝ))^p*Real.exp (-a*(r:ℝ))) := by ring
        _ ≤ V*D := mul_le_mul_of_nonneg_left (hgeom r) hV
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · refine ⟨fun _=>0,fun _=>(spinCutAlgebra _).zero_mem,?_⟩
      have hz : ‖regionalKrausColumn (fun j=>(0 : SpinCutMatrix (Site L))-A j)‖=1 := by
        simp only [zero_sub]; exact (norm_neg _).trans hA
      change (1+(r:ℝ))^p*‖regionalKrausColumn (fun j=>0-A j)‖≤_
      rw [hz,mul_one]
      have hr' : (r:ℝ)≤4*((s:ℝ)+1) := by exact_mod_cast le_of_not_gt hr
      exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+(r:ℝ)≤1+4*((s:ℝ)+1)) p).trans
        (le_add_of_nonneg_right (mul_nonneg hV hD))

end TFIMCKG
