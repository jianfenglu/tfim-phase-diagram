module
public import TFIMCKG.TFIMPartnerSourceShells
public import TFIMCKG.RegionalWeightedCTail

/-! The physical C-column estimate in the form fed by Corollary 5.9:
exponential approximation of an arbitrary undressed source suffices. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker CStarAlgebra MatrixOrder ComplexOrder

private def rpGrowth (M : ℝ) (k : ℕ) : ℝ :=
  (2+10*(2*(k:ℝ)+3)^2*M)*(5*(2*(k:ℝ)+1)^2*M)

private theorem rpGrowth_summable (M a : ℝ) (ha : 0<a) :
    Summable fun k : ℕ => rpGrowth M k*Real.exp (-a*(k:ℝ)) := by
  let u (p : ℕ) (k : ℕ) := (k:ℝ)^p*Real.exp (-a*(k:ℝ))
  have h (p : ℕ) : Summable (u p) := Real.summable_pow_mul_exp_neg_nat_mul _ ha
  apply (((((h 4).mul_left (800*M^2)).add ((h 3).mul_left (3200*M^2))).add
    ((h 2).mul_left (4400*M^2+40*M))).add (((h 1).mul_left (2400*M^2+40*M)).add
    ((h 0).mul_left (450*M^2+10*M)))).congr
  intro k; simp only [u,rpGrowth]; ring

/-- The far tail of the physical m_L is genuinely exponential, not just a
polynomial-error local approximation. At radius 2N+4 one loses a fixed
exponent only. The norm bound keeps the amplitude of the actual residual. -/
theorem tfim_dressed_source_exp_localization (K g c : ℝ) (hc : 0<c) :
    ∃ a A C : ℝ, 0<a ∧ 0≤A ∧ 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ : ℕ)
      (D : ℝ), 0≤D → ∀ (O : SpinCutMatrix (Site L)) (P : ℕ → SpinCutMatrix (Site L)),
      (∀ k, ℓ≤k → P k∈spinCutAlgebra ((spinLightConeBall b x k) : Set _)) →
      (∀ k, ℓ≤k → ‖O-P k‖ ≤ D*Real.exp (-c*(k:ℝ))) →
    let H := hamiltonian_isHermitian L b K g
    let M := max |K| |g|
    ‖entropyPartnerLeftSource H O‖ ≤
      (1/2+(5/4:ℝ)*(2*(ℓ:ℝ)+1)^2*M)*(‖O‖+D*Real.exp (-c*(ℓ:ℝ))) +
        A*D*Real.exp (-(c/2)*(ℓ:ℝ)) ∧
    ∀ (N : ℕ), ℓ≤N → ∃ V : SpinCutMatrix (Site L),
      V∈spinCutAlgebra ((spinLightConeBall b x (2*N+4)) : Set _) ∧
      ‖entropyPartnerLeftSource H O-V‖ ≤ C*(D+‖O‖)*Real.exp (-a*(N:ℝ)) := by
  obtain ⟨A,hA,hsrc⟩ := tfim_dressed_source_local_approx K g c hc
  let M := max |K| |g|
  let ν := 1+20*M*Real.exp 1
  let θ := Real.pi/(Real.pi+ν)
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  have hν : 0≤ν := by dsimp [ν]; positivity
  have hθ : 0<θ := div_pos Real.pi_pos (add_pos_of_pos_of_nonneg Real.pi_pos hν)
  let a := min (c/2) (θ/2)
  have ha : 0<a := lt_min (half_pos hc) (half_pos hθ)
  let h (k : ℕ) := rpGrowth M k*Real.exp (-(θ/2)*(k:ℝ))
  have hh : Summable h := rpGrowth_summable M (θ/2) (half_pos hθ)
  have h0 (k : ℕ) : 0≤h k := by dsimp [h,rpGrowth]; positivity
  let W := (sechExpMoment (θ*ν))^2
  let F := ∑' k,h k
  have hf : 0≤F := tsum_nonneg h0
  have hW : 0≤W := sq_nonneg _
  refine ⟨a,A,A+W*F,ha,hA,by positivity,?_⟩
  intro L b x ℓ D hD O P hp herr H _
  obtain ⟨hbound,hloc⟩ := hsrc L b x ℓ D hD O P hp herr
  refine ⟨hbound,?_⟩
  intro N hN
  obtain ⟨V,hV,hv⟩ := hloc N (2*N+4) hN (by omega)
  refine ⟨V,hV,hv.trans ?_⟩
  have hhN : h N≤F := by
    simpa [F] using hh.sum_le_tsum ({N} : Finset ℕ) (fun k _ => h0 k)
  have hn : 0≤(N:ℝ) := Nat.cast_nonneg _
  have h₁ : Real.exp (-(c/2)*(N:ℝ)) ≤ Real.exp (-a*(N:ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_right (min_le_left (c/2) (θ/2)) hn]
  have h₃ : Real.exp (-θ*(((2*N+4:ℕ):ℝ)-((N:ℝ)+2))) ≤
      Real.exp (-(θ/2)*(N:ℝ))*Real.exp (-a*(N:ℝ)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; push_cast
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right (c/2) (θ/2)) hn]
  have h₄ : ‖O‖+D*Real.exp (-c*(N:ℝ))≤D+‖O‖ := by
    have he : Real.exp (-c*(N:ℝ))≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left he hD]
  have h₅ : 0≤rpGrowth M N := by dsimp [rpGrowth]; positivity
  have hsum : A*D*Real.exp (-(c/2)*(N:ℝ)) ≤ A*(D+‖O‖)*Real.exp (-a*(N:ℝ)) := by gcongr; linarith [norm_nonneg O]
  calc
    _ = A*D*Real.exp (-(c/2)*(N:ℝ))+ W*rpGrowth M N*(‖O‖+D*Real.exp (-c*(N:ℝ)))*
          Real.exp (-θ*(((2*N+4:ℕ):ℝ)-((N:ℝ)+2))) := by dsimp only [W,rpGrowth]; ring
    _ ≤ A*(D+‖O‖)*Real.exp (-a*(N:ℝ)) + W*rpGrowth M N*(D+‖O‖)*
        (Real.exp (-(θ/2)*(N:ℝ))*Real.exp (-a*(N:ℝ))) := by
      apply add_le_add hsum; gcongr
    _ = A*(D+‖O‖)*Real.exp (-a*(N:ℝ)) + W*h N*(D+‖O‖)*Real.exp (-a*(N:ℝ)) := by dsimp only [h]; ring
    _ ≤ A*(D+‖O‖)*Real.exp (-a*(N:ℝ)) + W*F*(D+‖O‖)*Real.exp (-a*(N:ℝ)) := by gcongr
    _ = _ := by ring


private theorem rpSpin_mono {s : Type*} [Fintype s] [DecidableEq s] {S T : Set s} (h : S⊆T) :
    spinCutAlgebra S ≤ spinCutAlgebra T := by
  apply Algebra.adjoin_mono
  rintro _ ⟨x,hx,hP⟩; exact ⟨x,h hx,hP⟩

set_option maxHeartbeats 1000000 in
/-- C partner for the actual regional Gaussian semigroup and an arbitrary
Hermitian source satisfying the raw exponential local-approximation hypothesis
of Corollary 5.9. The actual fourth-root Gibbs dressing, its two ends on HS
inputs, and all Kraus labels are accounted for. F is the source error, U the
amplitude-sensitive source norm, and δ the dynamical column tail. -/
theorem tfimRegional_weightedC_HS_locality (K g c : ℝ) (hc : 0<c) :
    ∃ θ C a A C' : ℝ, 0<θ ∧ θ≤1 ∧ 0≤C ∧ 0<a ∧ 0≤A ∧ 0≤C' ∧
    ∀ (L : ℕ) (b : Boundary) (x : Site L) (B S : Finset (Site L)) (ℓ N r : ℕ),
      ℓ≤N → 0<r → (∀ y∈B, spinLightConeBall b y r ⊆ S) → spinLightConeBall b x (2*N+4) ⊆ S →
    ∀ (t : ℝ) (ht : 0≤t) (D : ℝ), 0≤D → ∀ (O : SpinCutMatrix (Site L))
      (P : ℕ → SpinCutMatrix (Site L)), O.IsHermitian →
      (∀ k, ℓ≤k → P k∈spinCutAlgebra ((spinLightConeBall b x k) : Set _)) →
      (∀ k, ℓ≤k → ‖O-P k‖ ≤ D*Real.exp (-c*(k:ℝ))) →
    let Φ := tfimRegionalSemigroupCP L b K g B t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let H := hamiltonian_isHermitian L b K g
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) H
    let E := regionalMatrixReindex (spinRegisterSplit S)
    let F := C'*(D+‖O‖)*Real.exp (-a*(N:ℝ))
    let U := (1/2+(5/4:ℝ)*(2*(ℓ:ℝ)+1)^2*(max |K| |g|))*(‖O‖+D*Real.exp (-c*(ℓ:ℝ))) +
      A*D*Real.exp (-(c/2)*(ℓ:ℝ))
    let δ := Real.sqrt (2*(t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))))
    ∃ D' : (SpinConfig (Site L) × SpinConfig (Site L)) × Bool → SpinCutMatrix S,
    ∀ Y : SpinCutMatrix (Site L),
      ∑ j,entropyTransportHSquared (entropyWeightedComm R
        (entropyTransportPartner (bohrMultiplier H gaussianParentBohrTimeMultiplier O) (entropyHermitianKrausList R Γ j)) Y -
        (let V := E.symm (D' j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))); V*Y+Y*Vᴴ)) ≤
        4*(F+(U+F)*δ)^2*entropyTransportHSquared Y := by
  obtain ⟨θ,C,hθ,hle,hC,hHS⟩ := tfimRegional_weightedC_HS_of_source_cut K g
  obtain ⟨a,A,C',ha,hA,hC',hcut⟩ := tfim_dressed_source_exp_localization K g c hc
  refine ⟨θ,C,a,A,C',hθ,hle,hC,ha,hA,hC',?_⟩
  intro L b x B S ℓ N r hN hr hB hs t ht D hD O P hO hp herr Φ Γ H R E F U δ
  obtain ⟨hU, hVs⟩ := hcut L b x ℓ D hD O P hp herr
  obtain ⟨V,hV,hF⟩ := hVs N hN
  have hVS : V∈spinCutAlgebra (S : Set _) := rpSpin_mono (fun _ hy => hs hy) hV
  obtain ⟨V',hb⟩ := hHS L b B S r hr hB t ht O V F hO hVS hF
  refine ⟨V',?_⟩
  intro Y
  have hNorm : ‖V‖ ≤ U+F := by
    have h₀ := norm_le_norm_add_norm_sub' V (entropyPartnerLeftSource H O)
    rw [norm_sub_rev V (entropyPartnerLeftSource H O)] at h₀
    exact h₀.trans (add_le_add hU hF)
  have hδ : 0≤δ := Real.sqrt_nonneg _
  have hF₀ : 0≤F := (norm_nonneg _).trans hF
  have hh : F+‖V‖*δ ≤ F+(U+F)*δ := by gcongr
  have hh₀ : 0≤F+‖V‖*δ := by positivity
  have hY : 0≤entropyTransportHSquared Y := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1
  exact (hb Y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh₀ hh 2) (by norm_num)) hY)

end TFIMCKG
