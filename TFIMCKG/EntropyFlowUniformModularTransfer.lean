module
public import TFIMCKG.EntropyFlowUniformModularShell
public import TFIMCKG.FilteredWeightedMoment
import all TFIMCKG.FilteredWeightedMoment

/-! Uniform compact-box shell summation and filtered true weighted HS action. The constants precede the rank, all couplings in the box, and the Hilbert-space trial matrix. -/
@[expose] public noncomputable section
universe uR
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra Kronecker BigOperators

set_option maxHeartbeats 850000 in
theorem entropyFlow_uniform_modular_expansion (M : ℝ) (hM : 0≤M) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ)
      {s : Type} (I : Finset s) (ℓ : s→ℕ) (A : s→ι→SpinCutMatrix (Site L)),
      (∀ k j,A k j∈spinCutAlgebra ((spinLightConeBall b x (ℓ k)) : Set _)) →
    ∀ t : ℝ,
    let S := spinLightConeBall b x r
    let H := hamiltonian_isHermitian L b K g
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ∃ P : ι→SpinCutMatrix S,
      (1+(r:ℝ))^p*‖regionalKrausColumn (fun j => E.symm (P j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        entropyModularFilter H (∑ k∈I,A k j) t)‖ ≤
        C*(1+|t|)^p*(∑ k∈I,(1+(ℓ k:ℝ))^(p+4)*‖regionalKrausColumn (A k)‖) := by
  obtain ⟨C,hC,h⟩ := entropyFlow_uniform_modular_shell_power.{uR} M hM p
  refine ⟨C,hC,?_⟩
  intro K g hKg ι _ _ L b x r s I ℓ A hA t S H E
  choose P hP using fun k => h K g hKg L b x (ℓ k) r (A k) (hA k) t
  refine ⟨fun j=>∑ k∈I,P k j,?_⟩
  let V (k : s) j := E.symm (P k j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))-entropyModularFilter H (A k j) t
  have er j : E.symm ((∑ k∈I,P k j) ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) -
        entropyModularFilter H (∑ k∈I,A k j) t=∑ k∈I,V k j := by
    let T := spinEmbedInterior S
    have hl : E.symm ((∑ k∈I,P k j) ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) = ∑ k∈I,T (P k j) :=
      map_sum T _ _
    rw [hl,entropyModularFilter_sum,← Finset.sum_sub_distrib]; rfl
  simp_rw [er]
  rw [regionalKrausColumn_sum]
  calc
    _ ≤ (1+(r:ℝ))^p*(∑ k∈I,‖regionalKrausColumn (V k)‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ k∈I,(1+(r:ℝ))^p*‖regionalKrausColumn (V k)‖ := Finset.mul_sum ..
    _ ≤ ∑ k∈I,C*(1+|t|)^p*(1+(ℓ k:ℝ))^(p+4)*‖regionalKrausColumn (A k)‖ := Finset.sum_le_sum fun k _ => hP k
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring

set_option maxHeartbeats 850000 in
theorem entropyFlow_uniform_modular_column_moment (M : ℝ) (hM : 0≤M) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L)
      (A : ι→SpinCutMatrix (Site L)) (D : ℝ), PhysicalColumnMoment b x (p+6) A D →
    ∀ t : ℝ, PhysicalColumnMoment b x p
      (fun j => entropyModularFilter (hamiltonian_isHermitian L b K g) (A j) t) (C*(1+|t|)^p*D) := by
  obtain ⟨F,hF,hdecomp⟩ := physicalColumnMoment_shell_expansion_uniform.{uR} p
  obtain ⟨G,hG,hlocal⟩ := entropyFlow_uniform_modular_expansion.{uR} M hM p
  let T := 1+2025*M^2
  have hT : 0≤T := by dsimp [T]; positivity
  refine ⟨(T+G)*F,by positivity,?_⟩
  intro K g hKg ι _ _ L b x A D hA t
  have hD : 0≤D := (norm_nonneg _).trans hA.1
  obtain ⟨N,V,hsum,hsupp,hW⟩ := hdecomp L b x A D hA
  let W := ∑ k∈Finset.range N,(1+((k+1:ℕ):ℝ))^(p+4)*‖regionalKrausColumn (V k)‖
  let h := hamiltonian_isHermitian L b K g
  let a := (1+|t|)^p
  have ha : 1≤a := one_le_pow₀ (by linarith [abs_nonneg t])
  have ha₀ : 0≤a := zero_le_one.trans ha
  constructor
  · have hh := tfim_filtered_expansion_norm K g p L b x (Finset.range N) (fun k => k+1) V hsupp t
    simp_rw [hsum] at hh
    apply hh.trans
    have hm : 0≤max |K| |g| := (abs_nonneg K).trans (le_max_left _ _)
    have hTmono : 1+2025*(max |K| |g|)^2≤T := by
      change 1+2025*(max |K| |g|)^2≤1+2025*M^2
      gcongr
    have hW0 : 0≤W := Finset.sum_nonneg (fun _ _=>by positivity)
    change (1+2025*(max |K| |g|)^2)*W≤(T+G)*F*a*D
    apply (mul_le_mul_of_nonneg_right hTmono hW0).trans
    calc
      _ ≤ T*(F*D) := mul_le_mul_of_nonneg_left hW hT
      _ ≤ (T+G)*(F*D) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hG) (mul_nonneg hF hD)
      _ ≤ ((T+G)*(F*D))*a := le_mul_of_one_le_right (by positivity) ha
      _ = _ := by ring
  · intro r
    obtain ⟨P,hP⟩ := hlocal K g hKg L b x r (Finset.range N) (fun k => k+1) V hsupp t
    simp_rw [hsum] at hP
    let S := spinLightConeBall b x r
    refine ⟨fun j => spinEmbedInterior S (P j),fun j => spinEmbedInterior_mem S (P j),hP.trans ?_⟩
    change G*a*W ≤ (T+G)*F*a*D
    calc
      _ ≤ G*a*(F*D) := mul_le_mul_of_nonneg_left hW (mul_nonneg hG ha₀)
      _ ≤ (T+G)*a*(F*D) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hT) ha₀) (mul_nonneg hF hD)
      _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem entropyFlow_uniform_modular_HS_moment (M : ℝ) (hM : 0≤M) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ {ι : Type uR} [Fintype ι] [DecidableEq ι], ∀ (L : ℕ) (b : Boundary) (x : Site L)
      (skew : Bool) (A : ι→SpinCutMatrix (Site L)) (D : ℝ),
    let H := hamiltonian_isHermitian L b K g
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) H
    (∀ j,partnerSignedAdjoint skew (A j)) →
    PhysicalColumnMoment b x (p+6) (fun j=>entropyKrausConjugate R (A j)) D →
    ∀ t : ℝ,
    let Z := C*(1+|t|)^p*D
    let F j := entropyModularFilter H (A j) t
    (∀ Y, ∑ j,entropyTransportHSquared (entropyWeightedComm R (F j) Y) ≤ 4*Z^2*entropyTransportHSquared Y) ∧
    ∀ r : ℕ, ∃ P : ι→SpinCutMatrix (Site L), (∀ j,P j∈spinCutAlgebra ((spinLightConeBall b x r) : Set _)) ∧
      ∀ Y,(1+(r:ℝ))^(2*p)*(∑ j,entropyTransportHSquared
        (partnerSignedAction skew (P j) Y - entropyWeightedComm R (F j) Y)) ≤ 4*Z^2*entropyTransportHSquared Y := by
  obtain ⟨C,hC,ht⟩ := entropyFlow_uniform_modular_column_moment.{uR} M hM p
  refine ⟨C,hC,?_⟩
  intro K g hKg ι _ _ L b x skew A D H R ha hA t Z F
  let V j := entropyKrausConjugate R (F j)
  obtain ⟨h₀,hr⟩ := ht K g hKg L b x _ D hA t
  have hv (j) : V j=entropyModularFilter H (entropyKrausConjugate R (A j)) t := entropyModularFilter_dressing H (A j) t
  simp_rw [← hv] at h₀ hr
  have hR : (R : SpinCutMatrix (Site L)).IsHermitian := by
    change (entropyGibbsFourthUnit _ H : SpinCutMatrix (Site L)).IsHermitian
    rw [entropyGibbsFourthUnit_val]; exact (gibbsFourthRoot_posDef _ _).isHermitian
  have he j Y : entropyWeightedComm R (F j) Y=partnerSignedAction skew (V j) Y :=
    partnerWeightedSigned skew R hR _ _ (entropyModularFilter_signed H skew (A j) (ha j) t)
  have hY (Y : SpinCutMatrix (Site L)) : 0≤entropyTransportHSquared Y :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1
  constructor
  · intro Y
    simp_rw [he]
    exact (fsHS skew V Y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₀ 2) (by norm_num)) (hY Y))
  · intro r
    obtain ⟨P,hP,hd⟩ := hr r
    refine ⟨P,hP,?_⟩
    intro Y
    simp_rw [he,fsDiff]
    let Q j := P j-V j
    let d : ℝ := (1+(r:ℝ))^p
    have hdist : d*‖regionalKrausColumn Q‖ ≤ Z := hd
    have hd₀ : 0≤d := by dsimp [d]; positivity
    have hR₂ : (1+(r:ℝ))^(2*p)=d^2 := by dsimp [d]; rw [← pow_mul,mul_comm p 2]
    rw [hR₂]
    calc
      _ ≤ d^2*(4*‖regionalKrausColumn Q‖^2*entropyTransportHSquared Y) :=
        mul_le_mul_of_nonneg_left (fsHS skew Q Y) (sq_nonneg _)
      _ = 4*(d*‖regionalKrausColumn Q‖)^2*entropyTransportHSquared Y := by ring
      _ ≤ 4*Z^2*entropyTransportHSquared Y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hd₀ (norm_nonneg _)) hdist 2) (by norm_num)) (hY Y)

end TFIMCKG
