module
public import TFIMCKG.EntropyFlowUniformDressedCSource
public import TFIMCKG.EntropyFlowUniformDressedH
public import TFIMCKG.TFIMKrausMomentApplications
import all TFIMCKG.RegionalPartnerColumns
import all TFIMCKG.TFIMKrausMomentApplications

/-! Box-uniform moment of the literal regional C column from the wrapped/undressed residual; all Kraus labels remain in the collective column. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra BigOperators Kronecker

set_option maxHeartbeats 1100000 in
theorem entropyFlow_uniform_regional_partner_column (M : ℝ) (hM : 0≤M) :
    ∃ θ C : ℝ, 0<θ ∧ θ≤1 ∧ 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L))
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
  obtain ⟨θ,C,hθ,hle,hC,H⟩ := entropyFlow_uniform_regional_dressedH_cut M hM
  refine ⟨θ,C,hθ,hle,hC,?_⟩
  intro K g hKg L b B S r hr hs t ht Φ Γ hQ R E δ O V η hV herr
  let h j := entropyKrausConjugate R (entropyHermitianKrausList R Γ j)
  let inj (P : SpinCutMatrix S) := E.symm (P ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))
  obtain ⟨P,hP⟩ := H K g hKg L b B S r hr hs t ht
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

set_option maxHeartbeats 1100000 in
theorem entropyFlow_uniform_regional_C_moment (M c : ℝ) (hM : 0≤M) (hc : 0<c) (p : ℕ) :
    ∃ θ A G₀ V₀ W : ℝ, 0<θ ∧ 0≤A ∧ 0≤G₀ ∧ 0≤V₀ ∧ 0≤W ∧
    ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (x : Site L) (B : Finset (Site L)) (ℓ s : ℕ), ℓ≤s →
    B⊆spinLightConeBall b x s → ∀ (t : ℝ) (ht : 0≤t), t*(B.card:ℝ)≤Real.exp (θ*(s:ℝ)) →
    ∀ (D : ℝ), 0≤D → ∀ (O : SpinCutMatrix (Site L)) (P : ℕ→SpinCutMatrix (Site L)),
    (∀ k, ℓ≤k → P k∈spinCutAlgebra ((spinLightConeBall b x k) : Set _)) →
    (∀ k, ℓ≤k → ‖O-P k‖≤D*Real.exp (-c*(k:ℝ))) →
    let U := (1/2+(5/4:ℝ)*(2*(ℓ:ℝ)+1)^2*M)*(‖O‖+D*Real.exp (-c*(ℓ:ℝ))) +
      A*D*Real.exp (-(c/2)*(ℓ:ℝ))
    let G := G₀*(D+‖O‖)
    let V := G+(U+G)*V₀
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
    PhysicalColumnMoment b x p (fun j=>entropyKrausConjugate R (tfimRegionalC L b K g B t ht O j))
      ((1+8*((s:ℝ)+1))^p*U+W*Real.sqrt (U*V)) := by
  obtain ⟨θ,C,hθ,_,hC,hdyn⟩ := entropyFlow_uniform_regional_partner_column M hM
  obtain ⟨a,A,J,ha,hA,hJ,hsrc⟩ := entropyFlow_uniform_dressed_source_exp_localization M c hM hc
  let α := (min a θ)/4
  have hα : 0<α := div_pos (lt_min ha hθ) (by norm_num)
  obtain ⟨W,hW,hM⟩ := physical_moment_of_exp_far p α hα
  let V₀ := Real.sqrt (2*C)
  have hV₀ : 0≤V₀ := Real.sqrt_nonneg _
  refine ⟨θ,A,J*Real.exp a,V₀,W,hθ,hA,mul_nonneg hJ (Real.exp_pos _).le,hV₀,hW,?_⟩
  intro K g hKg L b x B ℓ s hℓ hB t ht hclock D hD O P hP herr U G V R
  let H := hamiltonian_isHermitian L b K g
  let C' j := entropyKrausConjugate R (tfimRegionalC L b K g B t ht O j)
  obtain ⟨hU,hcut⟩ := hsrc K g hKg L b x ℓ D hD O P hP herr
  have hub : ‖entropyPartnerLeftSource H O‖≤U := hU
  have hU₀ : 0≤U := (norm_nonneg _).trans hub
  have hG₀ : 0≤G := by dsimp only [G]; positivity
  have hV : 0≤V := by dsimp only [V]; positivity
  have hC' : ‖regionalKrausColumn C'‖≤U := (tfimRegional_dressedC_norm_le L b K g B t ht O).trans hub
  have h := hM L b x (8*(s+1)) C' U V hV hC'
  have hn : ((8*(s+1):ℕ):ℝ)=8*((s:ℝ)+1) := by push_cast; ring
  rw [hn] at h
  apply h
  intro r hr
  let S := spinLightConeBall b x r
  let N := r/4
  have hℓN : ℓ≤N := by dsimp only [N]; omega
  have hNr : 2*N+4≤r := by dsimp only [N]; omega
  have hs : ∀y∈B,spinLightConeBall b y (r-s)⊆S :=
    fun _ hy=>spin_anchor_contains_subball b x s r (by omega) (hB hy)
  obtain ⟨Z,hZ,hE⟩ := hcut N hℓN
  let η := J*(D+‖O‖)*Real.exp (-a*(N:ℝ))
  have hZr : Z∈spinCutAlgebra (S : Set _) := rcmBallMono b x hNr hZ
  have hη : ‖entropyPartnerLeftSource H O-Z‖≤η := hE
  have hG : η≤G*Real.exp (-α*(r:ℝ)) := by
    have hn : (r:ℝ)≤4*((N:ℝ)+1) := by exact_mod_cast (show r≤4*(N+1) by dsimp [N]; omega)
    have hh : -a*(N:ℝ) ≤ a+-α*(r:ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_left hn ha.le
      have h₂ := mul_le_mul_of_nonneg_right (min_le_left a θ) (Nat.cast_nonneg (α:=ℝ) r)
      dsimp only [α]; linarith
    calc
      η ≤ J*(D+‖O‖)*(Real.exp a*Real.exp (-α*(r:ℝ))) := by
        dsimp only [η]; rw [← Real.exp_add]; gcongr
      _ = _ := by dsimp only [G]; ring
  have he : Real.exp (-α*(r:ℝ))≤1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) r])
  have hZG : ‖Z‖≤U+G := by
    have h₀ := norm_le_norm_add_norm_sub' Z (entropyPartnerLeftSource H O)
    rw [norm_sub_rev Z (entropyPartnerLeftSource H O)] at h₀
    exact h₀.trans (add_le_add hub (hη.trans (hG.trans (mul_le_of_le_one_right hG₀ he))))
  let δ := Real.sqrt (2*(t*(B.card:ℝ)*C*Real.exp (-θ*(((r-s:ℕ):ℝ)-1))))
  have hδ₀ : 0≤δ := Real.sqrt_nonneg _
  have hδ : δ≤V₀*Real.exp (-α*(r:ℝ)) := by
    apply (regional_sqrt_clock_tail hθ hC (by omega : 4*(s+1)<r) hclock).trans
    apply mul_le_mul_of_nonneg_left _ hV₀
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (min_le_right a θ) (Nat.cast_nonneg (α:=ℝ) r)
    dsimp only [α]; linarith
  obtain ⟨E,hE'⟩ := hdyn K g hKg L b B S (r-s) (by omega) hs t ht O Z η hZr hη
  let Q j := spinEmbedInterior S (E j)
  refine ⟨Q,fun j=>spinEmbedInterior_mem S (E j),?_⟩
  have hb : ‖regionalKrausColumn (fun j=>C' j-Q j)‖≤η+‖Z‖*δ := hE'
  calc
    _ = ‖regionalKrausColumn (fun j=>C' j-Q j)‖ := norm_sub_rev (regionalKrausColumn Q) (regionalKrausColumn C')
    _ ≤ _ := hb
    _ ≤ G*Real.exp (-α*(r:ℝ))+(U+G)*(V₀*Real.exp (-α*(r:ℝ))) :=
      add_le_add hG (mul_le_mul hZG hδ hδ₀ (add_nonneg hU₀ hG₀))
    _ = _ := by dsimp only [V]; ring

end TFIMCKG
