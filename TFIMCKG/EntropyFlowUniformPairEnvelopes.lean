module
public import TFIMCKG.EntropyFlowUniformHEnvelope
public import TFIMCKG.EntropyFlowUniformRegionalCMoment
public import TFIMCKG.EntropyFlowUniformRawResidual
public import TFIMCKG.RegionalEntropyPairScales
import all TFIMCKG.RegionalEntropyPairScales

/-! The common actual H/C scale budgets on a compact box. Only physical decay of the centered sources and nested absorption enter the C side. The product of budgets is summable, with no hidden dependence on volume or path. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra BigOperators

set_option maxHeartbeats 1800000 in
theorem entropyFlow_uniform_actual_entropy_pair_scales (B₀ clock b₀ M E Q : ℝ) (hB₀ : 0≤B₀) (hb : 0<b₀)
    (hM : 0≤M) (hE : 0≤E) (hQ : 0≤Q) (p : ℕ) :
    ∃ θ η a U V : ℝ, 0<θ ∧ 0<η ∧ 0<a ∧ 0≤U ∧ 0≤V ∧ ∀ r₀ : ℕ, 2≤r₀ →
    let R := regionalExpansionScale r₀
    let s := regionalCombinedCore θ η clock r₀
    let Dh (j : ℕ) := U*(1+(s j:ℝ))^(p+6)
    let Dc (j : ℕ) := V*(1+(s j:ℝ))^(p+8)*(1+(j:ℝ))*Real.exp (-a*(regionalPreviousScale r₀ j:ℝ))
    Summable (fun j=>Dh j*Dc j) ∧
    ∀ (K g : ℝ),max |K| |g|≤B₀ → ∀ (L : ℕ) (b : Boundary) (x : Site L) (o : SpinCutMatrix (Site L)), o.IsHermitian → ‖o‖≤Q →
      o∈spinCutAlgebra ((spinLightConeBall b x r₀) : Set (Site L)) →
    let Φ j := (regionalResidualChannel b K g clock x r₀ j : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    let O := regionalResidualIterate Φ o
    (∀j,‖Φ j o‖≤M*Real.exp (-b₀*(R j:ℝ))) →
    (∀ j k,k<j → ∀X,‖Φ j (Φ k X)-Φ j X‖≤(E*Real.exp (-b₀*(R j:ℝ)))*‖X‖) →
    ∀ (j : ℕ) (u v : ℝ),
    let t := Real.exp (clock*(1+(R j:ℝ))^4)
    let B := spinLightConeBall b x (R j)
    regionalEntropyHSBound b x K g p false (tfimRegionalH L b K g B t (Real.exp_pos _).le)
      ((1+|u|)^p*Dh j) u ∧
    regionalEntropyHSBound b x K g p true (tfimRegionalC L b K g B t (Real.exp_pos _).le (O j))
      ((1+|v|)^p*Dc j) v := by
  obtain ⟨θ,D,hθ,hD,hraw⟩ := entropyFlow_uniform_raw_residual_localization B₀ clock hB₀
  let c := θ/8
  have hc : 0<c := div_pos hθ (by norm_num)
  obtain ⟨θH,FH,H₀,hθH,hFH,hH₀,hH⟩ := entropyFlow_regionalH_uniform_envelope B₀ clock hB₀ p
  obtain ⟨θC,A,G₀,V₀,W,hθC,hA,hG₀,hV₀,hW,hCcol⟩ :=
    entropyFlow_uniform_regional_C_moment B₀ c hB₀ hc (p+6)
  obtain ⟨F,hF,hFilter⟩ := entropyFlow_uniform_modular_HS_moment.{0} B₀ hB₀ p
  let η := min θH θC
  have hη : 0<η := lt_min hθH hθC
  have hηH : η≤θH := min_le_left _ _
  have hηC : η≤θC := min_le_right _ _
  have hmag : max |B₀| |(0:ℝ)|=B₀ := by simp [abs_of_nonneg hB₀,hB₀]
  let q := p+6
  let M₀ := Q+M+E*Q
  have hM₀ : 0≤M₀ := by dsimp only [M₀]; positivity
  obtain ⟨a,C,ha,hC,hsCb⟩ := regionalCBudget_decay q B₀ 0 c b₀ A G₀ V₀ W (D*Q) M₀ hc hb hA hG₀ hV₀ hW (mul_nonneg hD hQ) hM₀
  let U := FH*((5:ℝ)^q+H₀)
  let V := F*C
  have hU : 0≤U := by dsimp only [U]; positivity
  have hV : 0≤V := mul_nonneg hF hC
  refine ⟨θ,η,a,U,V,hθ,hη,ha,hU,hV,?_⟩
  intro r₀ hr R s Dh Dc
  constructor
  · have hsum := regionalEntropyScales_summable θ η clock a hθ hη ha r₀ hr (2*q+2)
    apply (summable_nat_add_iff 1).mp
    refine (hsum.mul_left (2*U*V)).of_nonneg_of_le (fun j=> by dsimp only [Dh,Dc]; positivity) ?_
    intro j
    let t : ℝ := 1+(s (j+1):ℝ)
    have ht : 0≤t := by dsimp only [t]; positivity
    have hj : 1+((j+1:ℕ):ℝ)≤2*(1+(j:ℝ)) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
    change (U*t^q)*(V*t^(q+2)*(1+((j+1:ℕ):ℝ))*Real.exp (-a*(R j:ℝ)))≤2*U*V*(t^(2*q+2)*(1+(j:ℝ))*Real.exp (-a*(R j:ℝ)))
    calc
      _ ≤ (U*t^q)*(V*t^(q+2)*(2*(1+(j:ℝ)))*Real.exp (-a*(R j:ℝ))) := by gcongr
      _ = _ := by rw [show 2*q+2=q+(q+2) by omega,pow_add]; ring
  · intro K g hKg L b x o ho hn hloc Φ O hm habs j u v t B
    let ℓ := regionalResidualCore θ clock r₀ j
    have hℓs : ℓ≤s j := le_max_left ..
    have hrj : regionalPreviousScale r₀ j≤ℓ := by
      have h₁ := (regionalClockRadius_controls θ clock hθ (R j)).1
      have h₂ : regionalPreviousScale r₀ j≤R j := by cases j with
        | zero=>exact Nat.zero_le _
        | succ i=>exact (regionalExpansionScale_strictMono r₀ hr).monotone (Nat.le_succ i)
      change regionalPreviousScale r₀ j≤4*(regionalClockRadius θ clock (R j)+1)+1; omega
    have how (j : ℕ) : ‖O j‖≤M₀*(1+(j:ℝ))*Real.exp (-b₀*(regionalPreviousScale r₀ j:ℝ)) := by
      cases j with
      | zero=>simpa [O,regionalResidualIterate,regionalPreviousScale] using hn.trans (by dsimp [M₀]; nlinarith [mul_nonneg hE hQ] : Q≤M₀)
      | succ i=>
        have h := (tfimRegional_residual_decomposition L b K g clock b₀ hb x r₀ hr o M E hM hE hm habs).1 i
        apply h.trans (mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le)
        have hi : 0≤(i:ℝ) := Nat.cast_nonneg _
        have ht1 := mul_le_mul_of_nonneg_left hn (mul_nonneg hi hE)
        change M+(i:ℝ)*E*‖o‖≤M₀*(1+((i+1:ℕ):ℝ))
        push_cast; dsimp only [M₀]
        nlinarith only [ht1,mul_nonneg hi hQ,mul_nonneg hi hM,hQ,hM,mul_nonneg hE hQ]
    obtain ⟨P,hP⟩ := hraw K g hKg L b x r₀ hr o hloc j
    have he' (k : ℕ) (hk : ℓ≤k) : ‖O j-P k‖≤D*Q*Real.exp (-c*(k:ℝ)) :=
      ((hP k hk).2.2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hD) (Real.exp_pos _).le)
    have hsClock : regionalClockRadius η clock (R j)≤s j := le_max_right _ _
    have hrS := (regionalClockRadius_controls η clock hη (R j)).1.trans hsClock
    have hSH : regionalClockRadius θH clock (R j)≤s j := by
      apply le_trans ?_ hsClock
      unfold regionalClockRadius
      apply Nat.ceil_le_ceil
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_left (by positivity) hη hηH
    have hh := hH K g hKg L b x r₀ j (s j) hSH u
    have hB : B⊆spinLightConeBall b x (s j) := by
      intro y hy
      exact (mem_spinLightConeBall_iff_dist b x y (s j)).mpr
        (((mem_spinLightConeBall_iff_dist b x y (R j)).mp hy).trans_le hrS)
    have hClock : t*(B.card:ℝ)≤Real.exp (θC*(s j:ℝ)) := by
      apply ((regionalClockRadius_controls η clock hη (R j)).2.2 L b x).trans
      apply Real.exp_le_exp.mpr
      exact mul_le_mul hηC (by exact_mod_cast hsClock) (Nat.cast_nonneg _) hθC.le
    let H := hamiltonian_isHermitian L b K g
    let RC := entropyGibbsFourthUnit (hamiltonian L b K g) H
    let C' := tfimRegionalC L b K g B t (Real.exp_pos _).le (O j)
    let Cb := regionalCBudget q B₀ 0 c A G₀ V₀ W (D*Q) ‖O j‖ ℓ (s j)
    have hmC : PhysicalColumnMoment b x q (fun k=>entropyKrausConjugate RC (C' k)) Cb := by
      have h := hCcol K g hKg L b x B ℓ (s j) hℓs hB t (Real.exp_pos _).le hClock
        (D*Q) (mul_nonneg hD hQ) (O j) P (fun k hk=>(hP k hk).1) he'
      simpa only [Cb,regionalCBudget,hmag] using h
    have hOC : (O j).IsHermitian := residualHermitian b K g clock x r₀ o ho j
    have hSign (k) : partnerSignedAdjoint true (C' k) := by
      unfold C' tfimRegionalC tfimRegionalH
      exact entropyTransportPartner_conjTranspose
        (entropyPartnerFilter_isHermitian H hOC) (entropyHermitianKrausList_isHermitian _ _ k)
    have hC' := hFilter K g hKg L b x true C' Cb hSign hmC v
    let T : ℝ := 1+(s j:ℝ)
    have hT : 1≤T := by dsimp only [T]; linarith [Nat.cast_nonneg (α:=ℝ) (s j)]
    have hT₀ := zero_le_one.trans hT
    have hTq := one_le_pow₀ (n:=q) hT
    have h₁ : (1+4*((s j:ℝ)+1))^q+H₀ ≤ ((5:ℝ)^q+H₀)*T^q := by
      rw [add_comm (s j:ℝ) 1]
      calc
        _ ≤ (5*T)^q+H₀*T^q := add_le_add (pow_le_pow_left₀ (by positivity) (by change 1+4*T≤5*T; linarith) q)
          (le_mul_of_one_le_right hH₀ hTq)
        _ = _ := by rw [mul_pow]; ring
    have hcb₀ : 0≤Cb := budgetNonneg q B₀ 0 c A G₀ V₀ W (D*Q) ‖O j‖ ℓ (s j) hA hG₀ hV₀ hW (mul_nonneg hD hQ) (norm_nonneg _)
    have hcb : Cb≤C*T^(q+2)*(1+(j:ℝ))*Real.exp (-a*(regionalPreviousScale r₀ j:ℝ)) :=
      hsCb ℓ (s j) j _ hrj hℓs _ (norm_nonneg _) (how j)
    constructor
    · apply regionalEntropyHSBound_mono (by positivity) _ hh
      have hu : 0≤(1+|u|)^p := by positivity
      calc
        _ ≤ (1+|u|)^p*(FH*(((5:ℝ)^q+H₀)*T^q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hFH) hu
        _ = _ := by dsimp only [U,Dh,T,q]; ring
    · apply regionalEntropyHSBound_mono (mul_nonneg (mul_nonneg hF (by positivity)) hcb₀) _ hC'
      have hv : 0≤(1+|v|)^p := by positivity
      calc
        _ ≤ F*(1+|v|)^p*(C*T^(q+2)*(1+(j:ℝ))*Real.exp (-a*(regionalPreviousScale r₀ j:ℝ))) :=
          mul_le_mul_of_nonneg_left hcb (mul_nonneg hF hv)
        _ = _ := by dsimp only [Dc,V,T,q]; ring


end TFIMCKG
