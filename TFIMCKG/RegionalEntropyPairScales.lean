module
public import TFIMCKG.RegionalScaleSum

/-! The actual two endpoint families of Appendix A Lemmas 7.2--7.4, with
volume-uniform, scale-summable product of their independent envelopes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra BigOperators

theorem regionalEntropyHSBound_mono {L : ℕ} {b : Boundary} {x : Site L} {K g : ℝ} {p : ℕ} {skew : Bool}
    {ι : Type*} [Fintype ι] {A : ι→SpinCutMatrix (Site L)} {t Z W : ℝ} (hZ : 0≤Z) (hle : Z≤W)
    (h : regionalEntropyHSBound b x K g p skew A Z t) : regionalEntropyHSBound b x K g p skew A W t := by
  have hp (Y : SpinCutMatrix (Site L)) : 4*Z^2*entropyTransportHSquared Y≤4*W^2*entropyTransportHSquared Y := by
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ hle 2) (by norm_num))
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1
  obtain ⟨hg,hl⟩ := h
  exact ⟨fun Y=>(hg Y).trans (hp Y),fun r=>by obtain ⟨P,hP,he⟩ := hl r; exact ⟨P,hP,fun Y=>(he Y).trans (hp Y)⟩⟩

private theorem budgetNonneg (p : ℕ) (K g c A G V W D o : ℝ) (ℓ s : ℕ)
    (hA : 0≤A) (_hG : 0≤G) (_hV : 0≤V) (hW : 0≤W) (hD : 0≤D) (ho : 0≤o) :
    0≤regionalCBudget p K g c A G V W D o ℓ s := by
  dsimp only [regionalCBudget]; have hm : 0≤max |K| |g| := (abs_nonneg _).trans (le_max_left ..); positivity

private theorem residualHermitian {L : ℕ} (b : Boundary) (K g clock : ℝ) (x : Site L) (r₀ : ℕ)
    (o : SpinCutMatrix (Site L)) (ho : o.IsHermitian) (j : ℕ) :
    (regionalResidualIterate (fun k=>(regionalResidualChannel b K g clock x r₀ k :
      SpinCutMatrix (Site L)→SpinCutMatrix (Site L))) o j).IsHermitian := by
  induction j with
  | zero=>exact ho
  | succ k ih=>
    let Φ := regionalResidualChannel b K g clock x r₀ k
    let X := regionalResidualIterate (fun i=>(regionalResidualChannel b K g clock x r₀ i :
      SpinCutMatrix (Site L)→SpinCutMatrix (Site L))) o k
    let B := spinLightConeBall b x (regionalExpansionScale r₀ k)
    let p (i : B×Fin 3) := pauliProposals L (i.1.1,i.2)
    have hu := gaussianRegionalSemigroupCP_unital (hamiltonian_isHermitian L b K g) p
      (fun _=>pauliProposals_isHermitian L _) (Real.exp (clock*(1+(regionalExpansionScale r₀ k:ℝ))^4)) (Real.exp_pos _).le
    have ht := (entropyCanonicalKraus_of_unital_cp Φ hu).1 X
    change (Φ X)ᴴ=Φ X
    have hx : Xᴴ=X := ih.eq
    rw [ht]; simp only [entropyKrausChannel,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hx,Matrix.mul_assoc]

def regionalPreviousScale (r₀ : ℕ) : ℕ→ℕ
  | 0=>0
  | j+1=>regionalExpansionScale r₀ j

set_option maxHeartbeats 1800000 in
/-- Physical endpoint theorem for the entire true source hierarchy.
Assumptions are just the two length-scale effects used to force residual
norm decay (Proposition 5.7 on o and Lemma 5.8). Neither input residual
approximations, modular/Kraus localization, clock or rank bounds, nor
summability of the envelopes are assumptions. -/
theorem tfimRegional_all_entropy_pair_scales (K g clock b₀ M E Q : ℝ) (hb : 0<b₀)
    (hM : 0≤M) (hE : 0≤E) (hQ : 0≤Q) (p : ℕ) :
    ∃ θ η a U V : ℝ, 0<θ ∧ 0<η ∧ 0<a ∧ 0≤U ∧ 0≤V ∧ ∀ r₀ : ℕ, 2≤r₀ →
    let R := regionalExpansionScale r₀
    let s := regionalCombinedCore θ η clock r₀
    let Dh (j : ℕ) := U*(1+(s j:ℝ))^(p+6)
    let Dc (j : ℕ) := V*(1+(s j:ℝ))^(p+8)*(1+(j:ℝ))*Real.exp (-a*(regionalPreviousScale r₀ j:ℝ))
    Summable (fun j=>Dh j*Dc j) ∧
    ∀ (L : ℕ) (b : Boundary) (x : Site L) (o : SpinCutMatrix (Site L)), o.IsHermitian → ‖o‖≤Q →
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
  obtain ⟨θ,D,hθ,hD,hraw⟩ := tfimRegional_raw_residual_localization K g clock
  let c := θ/8
  have hc : 0<c := div_pos hθ (by norm_num)
  obtain ⟨η,F,H₀,A,G₀,V₀,W,hη,hF,hH₀,hA,hG₀,hV₀,hW,hend⟩ := tfimRegional_filtered_entropy_endpoints K g c clock hc p
  let q := p+6
  let M₀ := Q+M+E*Q
  have hM₀ : 0≤M₀ := by dsimp only [M₀]; positivity
  obtain ⟨a,C,ha,hC,hsCb⟩ := regionalCBudget_decay q K g c b₀ A G₀ V₀ W (D*Q) M₀ hc hb hA hG₀ hV₀ hW (mul_nonneg hD hQ) hM₀
  let U := F*((5:ℝ)^q+H₀)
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
  · intro L b x o ho hn hloc Φ O hm habs j u v t B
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
    obtain ⟨P,hP⟩ := hraw L b x r₀ hr o hloc j
    have he' (k : ℕ) (hk : ℓ≤k) : ‖O j-P k‖≤D*Q*Real.exp (-c*(k:ℝ)) :=
      ((hP k hk).2.2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hD) (Real.exp_pos _).le)
    have h := hend L b x (R j) ℓ (D*Q) (mul_nonneg hD hQ) (O j) P (residualHermitian b K g clock x r₀ o ho j)
      (fun k hk=>(hP k hk).1) he' u v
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
    let Cb := regionalCBudget q K g c A G₀ V₀ W (D*Q) ‖O j‖ ℓ (s j)
    have hcb₀ : 0≤Cb := budgetNonneg q K g c A G₀ V₀ W (D*Q) ‖O j‖ ℓ (s j) hA hG₀ hV₀ hW (mul_nonneg hD hQ) (norm_nonneg _)
    have hcb : Cb≤C*T^(q+2)*(1+(j:ℝ))*Real.exp (-a*(regionalPreviousScale r₀ j:ℝ)) :=
      hsCb ℓ (s j) j _ hrj hℓs _ (norm_nonneg _) (how j)
    constructor
    · apply regionalEntropyHSBound_mono (by positivity) _ h.1
      exact (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hF (by positivity))).trans_eq (by dsimp only [U,Dh,T]; ring)
    · apply regionalEntropyHSBound_mono (mul_nonneg (mul_nonneg hF (by positivity)) hcb₀) _ h.2
      exact (mul_le_mul_of_nonneg_left hcb (mul_nonneg hF (by positivity))).trans_eq (by dsimp only [Dc,V,T,q];ring)

end TFIMCKG
