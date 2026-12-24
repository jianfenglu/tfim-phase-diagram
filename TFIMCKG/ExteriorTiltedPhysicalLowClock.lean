module
public import TFIMCKG.ExteriorTiltedUniformCollar
public import TFIMCKG.ExteriorTiltedPhysicalDiffusion
public import TFIMCKG.ExteriorTransportStretchScalar
import all TFIMCKG.ExteriorTiltedUniformCollar
import all TFIMCKG.ExteriorFarTFIMHeatAndSource

/-! The two independent low-frequency estimates in (6.6) act on the
same tilted Hamiltonian and the same regional Gaussian semigroup. The
source common cut and the defect's central cut need not coincide. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ}

/-- Spend the actual quartic clock inside the exponential mismatch
collar, including—not suppressing—the proposal-region cardinality. -/
theorem exterior_tilted_low_clock_mismatch (M : ℝ) (hM : 0≤M) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧ ∀ (K g : ℝ),max |K| |g|≤M →
      ∀ (L : ℕ) (b : Boundary) (x : Site L) (r ℓ : ℕ)
        (k D : ℝ),0≤k → 2≤D → 2*(k+c)≤c*D →
        D*(1+(r:ℝ))^4≤(ℓ:ℝ) →
      let B := spinLightConeBall b x r
      let Y := spinLightConeBall b x ℓ
      let t := Real.exp (k*(1+(r:ℝ))^4)
      ∀ (F : SpinCutMatrix (Site L)) (hF : F.IsHermitian),
      F∈spinCutAlgebra ((Y:Set (Site L))ᶜ) →
      let hQ := (hamiltonian_isHermitian L b K g).add hF
      let hH := hamiltonian_isHermitian L b K g
      let p := exteriorTFIMRegionalProposal L B
      ‖exteriorDoubledHeatEuclidean hQ p t-exteriorDoubledHeatEuclidean hH p t‖ ≤
        (C*(1+2/(c/4)+2/(c/4)^2))*Real.exp (-(c/4)*(ℓ:ℝ)) := by
  obtain ⟨C,c,hC,hc,hMism⟩ := exterior_tilted_uniform_ball_heat_difference M hM
  refine ⟨C,c,hC,hc,?_⟩
  intro K g hKg L b x r ℓ k D hk hD hDb hclock B Y t F hF hFs hQ hH p
  obtain ⟨hrℓ,h2,_⟩ := exterior_quartic_rule_bounds D hD r ℓ hclock
  have hclo := exterior_heat_clock_cut_scalar k c D hk hc hD hDb r ℓ hclock
  have hcard : (B.card:ℝ)≤((ℓ:ℝ)+1)^2 := by
    have hh : (B.card:ℝ)≤(2*(r:ℝ)+1)^2 := by
      exact_mod_cast card_spinLightConeBall_le_square b x r
    exact hh.trans (pow_le_pow_left₀ (by positivity) (by linarith only [h2]) 2)
  have hpoly := exterior_tilt_quad_mul_exp_neg_le (c/4) (ℓ:ℝ) (by positivity) (by positivity)
  have h₀ := hMism K g hKg L b x r ℓ hrℓ t (Real.exp_pos _).le F hF hFs
  change ‖exteriorDoubledHeatEuclidean hQ p t-exteriorDoubledHeatEuclidean hH p t‖≤_ at h₀
  calc
    _ ≤ t*(B.card:ℝ)*C*Real.exp (-c*((ℓ:ℝ)-(r:ℝ)-1)) := h₀
    _ = ((B.card:ℝ)*C)*(t*Real.exp (-c*((ℓ:ℝ)-(r:ℝ)-1))) := by ring
    _ ≤ (((ℓ:ℝ)+1)^2*C)*Real.exp (-c*(ℓ:ℝ)/2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hcard hC) hclo (by positivity) (by positivity)
    _ = (C*Real.exp (-(c/4)*(ℓ:ℝ)))*(((ℓ:ℝ)+1)^2*Real.exp (-(c/4)*(ℓ:ℝ))) := by
      have he : Real.exp (-c*(ℓ:ℝ)/2)=Real.exp (-(c/4)*(ℓ:ℝ))*Real.exp (-(c/4)*(ℓ:ℝ)) := by
        rw [←Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq (by ring)

def exteriorTiltFarFixedClockCoefficient (K g d e : ℝ) : ℝ :=
  let θ := exteriorFarVelocityFraction K g
  let κ := θ*exteriorFarVelocity K g
  (2*exteriorFarGaussianZeroth*exteriorFarFrequencyMoment)*
    exteriorFarGaussianClock κ (2*d) (2*e)

/-- Exact physical (6.6) commutator at one low clock. The central and
proposal geometry are actual finsets. F has no norm hypothesis. -/
theorem exterior_tilted_low_clock_far (b : Boundary) (K g : ℝ)
    (i x : Site L) (r R rj : ℕ) (hr : r≤R)
    (O O₀ : SpinCutMatrix (Site L×Bool)) (hO : O.IsHermitian)
    (F : SpinCutMatrix (Site L)) (hF : F.IsHermitian)
    (d t : ℝ) (hd : ‖O-O₀‖≤d) (ht : 0≤t) :
    let C := spinLightConeBall b i r
    let U := spinLightConeBall b i R
    let B := spinLightConeBall b x rj
    O₀∈spinCutAlgebra (excitationPairedSet C:Set (Site L×Bool)) →
    F∈spinCutAlgebra ((U:Set (Site L))ᶜ) →
    Disjoint U B →
    let hQ := (hamiltonian_isHermitian L b K g).add hF
    let P₀ := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L B) t
    let A := exteriorLRPairedMap (Site L) O
    let e := (2+10*(C.card:ℝ)*max |K| |g|)*‖O₀‖*
      Real.exp (-(exteriorFarVelocityFraction K g)*((R-1-r:ℕ):ℝ))
    ‖exteriorTiltCLMComm P₀ A‖ ≤
      t*(3*(B.card:ℝ))*exteriorTiltFarFixedClockCoefficient K g d e := by
  intro C U B hOC hFU hUB hQ P₀ A e
  have h :=
    (exterior_far_tfim_heat_and_source b K g i r R hr O O₀ hO F 0 hF
      B ∅ d t hd ht hOC hFU hUB ((spinCutAlgebra ((∅:Finset (Site L)):Set (Site L))).zero_mem)
      (by simp)).1
  unfold exteriorTiltCLMComm
  rw [norm_sub_rev]
  simpa only [exteriorTiltFarFixedClockCoefficient,e,C,A,P₀,mul_assoc] using h

/-- Once low clocks obey the one explicit scalar bound, their full
physical low/high residue is exactly S^Q0−T (not a substitute dynamics).
The additional S^Q0−S source difference is paid as a coefficient of
the tilted defect. -/
theorem exterior_tilted_606_residue {Q Q₀ : SpinCutMatrix (Site L)}
    (hQ : Q.IsHermitian) (hQ₀ : Q₀.IsHermitian)
    (X : SpinCutMatrix (Site L))
    (B : ℕ→Finset (Site L)) (t : ℕ→ℝ) (ht : ∀j,0≤t j)
    (D : ExteriorLROp (Site L)) (N : ℕ) (d e f : ℝ)
    (hd : 0≤d) (he : 0≤e) (hf : 0≤f)
    (c : ℕ→ℝ) (hc : ∀j,0≤c j) (hcS : Summable c) :
    let S := exteriorNormalizedGibbsSource hQ X
    let S₀ := exteriorNormalizedGibbsSource hQ₀ X
    let Ω := gaussianVectorizeEquiv _ (gibbsSqrt Q₀ hQ₀)
    let P j := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (B j)) (t j)
    let P₀ j := exteriorDoubledHeatEuclidean hQ₀ (exteriorTFIMRegionalProposal L (B j)) (t j)
    let A := purificationTransportIterate S P
    let T := ∑' j,purificationTransportTerm S P j
    (∀j,‖A j‖≤c j) →
    (∀j<N,‖P₀ j-P j‖≤d) →
    (∀j<N,‖exteriorTiltCLMComm (P₀ j) D‖≤e) →
    ‖S₀-S‖≤f →
    ‖(S₀-T) (D Ω)‖≤
      (f+2*d*(∑ j∈Finset.range N,c j)+2*(∑'j,c (j+N)))*‖D Ω‖+
        2*e*(∑ j∈Finset.range N,c j) := by
  intro S S₀ Ω P P₀ A T hA hStatic hFar hSource
  have hP (j : ℕ) : ‖P j‖≤1 := by
    unfold P
    rw [exterior_doubled_heat_eq_generator_exp]
    exact exterior_doubled_generator_semigroup_contraction hQ _
      (fun a=>pauliProposals_isHermitian L _) (fun a=>norm_pauliProposals_spectral_le ..) (t j) (ht j)
  have hSA : Summable (fun j=>‖A j‖) :=
    hcS.of_nonneg_of_le (fun _=>norm_nonneg _) hA
  have hres := purificationTransport_residue_from_summability S P hP hSA
  have hsum := (purificationTransport_summable_of_iterate S P hP hSA).2
  have heq : S-T=∑'j,purificationTransportResidual S P j := by
    change T+(∑'j,purificationTransportResidual S P j)=S at hres
    calc
      _ = (T+(∑'j,purificationTransportResidual S P j))-T :=
        congrArg (fun V=>V-T) hres.symm
      _ = _ := by abel
  let ev := ContinuousLinearMap.apply ℂ (ExteriorSpinHilbert (Site L)) (D Ω)
  have hEval : ((∑'j,purificationTransportResidual S P j) (D Ω)) =
      ∑'j,((1+P j)*A j*(1-P j)) (D Ω) := by
    exact ev.map_tsum hsum
  have h := exterior_tilted_physical_diffusion_remainder hQ hQ₀ B t ht D A N d e hd he c hc hcS hA
    hStatic hFar
  have hf' : ‖(S₀-S) (D Ω)‖≤f*‖D Ω‖ :=
    ((S₀-S).le_opNorm _).trans (mul_le_mul_of_nonneg_right hSource (norm_nonneg _))
  have hsplit : S₀-T=(S₀-S)+(S-T) := by abel
  rw [hsplit,add_apply,heq,hEval]
  exact ((norm_add_le ..).trans (add_le_add hf' h)).trans_eq (by ring)

/-- Near-source alternative to the far diffusion estimate: simply
test on the stationary tilted Gibbs vector, equivalently commutate
the exact tilted heat against the identity. -/
theorem exterior_tilted_606_near_residue {Q Q₀ : SpinCutMatrix (Site L)}
    (hQ : Q.IsHermitian) (hQ₀ : Q₀.IsHermitian)
    (X : SpinCutMatrix (Site L))
    (B : ℕ→Finset (Site L)) (t : ℕ→ℝ) (ht : ∀j,0≤t j)
    (N : ℕ) (d f : ℝ) (hd : 0≤d) (hf : 0≤f)
    (c : ℕ→ℝ) (hc : ∀j,0≤c j) (hcS : Summable c) :
    let S := exteriorNormalizedGibbsSource hQ X
    let S₀ := exteriorNormalizedGibbsSource hQ₀ X
    let Ω := gaussianVectorizeEquiv _ (gibbsSqrt Q₀ hQ₀)
    let P j := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (B j)) (t j)
    let P₀ j := exteriorDoubledHeatEuclidean hQ₀ (exteriorTFIMRegionalProposal L (B j)) (t j)
    let A := purificationTransportIterate S P
    let T := ∑' j,purificationTransportTerm S P j
    (∀j,‖A j‖≤c j) →
    (∀j<N,‖P₀ j-P j‖≤d) →
    ‖S₀-S‖≤f →
    ‖(S₀-T) Ω‖≤(f+2*d*(∑ j∈Finset.range N,c j)+2*(∑'j,c (j+N)))*‖Ω‖ := by
  intro S S₀ Ω P P₀ A T hA hStatic hSource
  have h := exterior_tilted_606_residue hQ hQ₀ X B t ht 1 N d 0 f hd (by norm_num) hf
    c hc hcS hA hStatic (fun j h=>by simp [exteriorTiltCLMComm]) hSource
  simpa only [one_apply_eq_self, mul_zero,zero_mul,add_zero] using h

end TFIMCKG
