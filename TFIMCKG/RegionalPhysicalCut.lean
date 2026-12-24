module

public import TFIMCKG.RegionalCoherentShift
public import TFIMCKG.GaussianDiagonalIntegrability

/-! Exponential locality of the original sitewise physical Gaussian generator,
including its coherent correction, in the induced matrix operator norm. -/

@[expose] public noncomputable section

namespace TFIMCKG
open MeasureTheory
open scoped Matrix BigOperators

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

section Product
open scoped Matrix.Norms.L2Operator

private theorem pPairBound (Q R S : Matrix n n ℂ) {v s b d : ℝ}
    (hq : ∀ z, ‖heisenbergTime Q (gaussianJump Q S z) v‖ ≤ b)
    (hr : ∀ z, ‖heisenbergTime R (gaussianJump R S z) v‖ ≤ b)
    (hd : ∀ z, ‖heisenbergTime Q (gaussianJump Q S z) v -
      heisenbergTime R (gaussianJump R S z) v‖ ≤ d) (z : ℝ) :
    ‖shiftedRatePair Q S s v z - shiftedRatePair R S s v z‖ ≤ Real.exp (2*s^2) * (2*b*d) := by
  let A h w := heisenbergTime h (gaussianJump h S w) v
  let u := -z+2*s
  let w := z+2*s
  have hb := (norm_nonneg _).trans (hq u)
  have hdn := (norm_nonneg _).trans (hd u)
  have he : A Q u * A Q w - A R u * A R w =
    (A Q u-A R u)*A Q w + A R u*(A Q w-A R w) := by noncomm_ring
  unfold shiftedRatePair
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change ‖A Q u * A Q w - A R u * A R w‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖(A Q u-A R u)*A Q w‖ + ‖A R u*(A Q w-A R w)‖ := norm_add_le _ _
    _ ≤ d*b + b*d := add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul (hd u) (hq w) (norm_nonneg _) hdn)) ((norm_mul_le _ _).trans
      (mul_le_mul (hr u) (hd w) (norm_nonneg _) hb))
    _ = _ := by ring

end Product

section Integrals
open scoped Matrix.Norms.Operator

private def pEmbed :
    Matrix n n ℂ →L[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  Matrix.toEuclideanCLM.toAlgEquiv.toLinearMap.toContinuousLinearMap

/-- Integration in the Bochner model used to define physical CKG preserves
the spectral norm inequality, not just a coordinate or Hilbert-Schmidt norm. -/
private theorem pIntegral (w d : ℝ → ℝ) (F G : ℝ → Matrix n n ℂ)
    (hw : ∀ t, 0 ≤ w t) (hf : gaussianBochnerIntegrable (fun t => w t • F t))
    (hg : gaussianBochnerIntegrable (fun t => w t • G t))
    (hi : Integrable (fun t => w t * d t))
    (hb : ∀ t, ‖pEmbed (F t - G t)‖ ≤ d t) :
    ‖pEmbed ((∫ t, w t • F t) - ∫ t, w t • G t)‖ ≤ ∫ t, w t * d t := by
  let f (t : ℝ) := w t • F t - w t • G t
  have hfi : gaussianBochnerIntegrable f := hf.sub hg
  let E := (pEmbed (n := n)).restrictScalars ℝ
  have hcomm : (∫ t : ℝ, E (f t)) = E (∫ t : ℝ, f t) := E.integral_comp_comm hfi
  rw [← integral_sub hf hg]
  change ‖E (∫ t : ℝ, f t)‖ ≤ _
  rw [← hcomm]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (E.integrable_comp hfi).norm hi
  intro t
  dsimp only [f]
  rw [← smul_sub]
  have hh : ‖E (w t • (F t - G t))‖ = w t * ‖E (F t-G t)‖ := by
    calc
      _ = ‖w t • E (F t-G t)‖ := congrArg norm (E.map_smul (w t) (F t-G t))
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw t)]
  change ‖E (w t • (F t-G t))‖ ≤ _
  rw [hh]
  exact mul_le_mul_of_nonneg_left (hb t) (hw t)

private def pSlice (Q S : Matrix n n ℂ) (s v : ℝ) :=
  ∫ z : ℝ, gaussianWeight z • shiftedRatePair Q S s v z
private def pSide (Q : Matrix n n ℂ) (p : ι → Matrix n n ℂ) (s v : ℝ) :=
  ∑ a, pSlice Q (p a) s v

private theorem pSliceBound {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (S : Matrix n n ℂ) (hS : S.IsHermitian) {v s b d : ℝ}
    (hq : ∀ z, ‖pEmbed (heisenbergTime Q (gaussianJump Q S z) v)‖ ≤ b)
    (hr : ∀ z, ‖pEmbed (heisenbergTime R (gaussianJump R S z) v)‖ ≤ b)
    (hd : ∀ z, ‖pEmbed (heisenbergTime Q (gaussianJump Q S z) v -
      heisenbergTime R (gaussianJump R S z) v)‖ ≤ d) :
    ‖pEmbed (pSlice Q S s v - pSlice R S s v)‖ ≤
      (∫ z : ℝ, gaussianWeight z) * (Real.exp (2*s^2)*(2*b*d)) := by
  have h := pIntegral gaussianWeight (fun _ => Real.exp (2*s^2)*(2*b*d))
    (shiftedRatePair Q S s v) (shiftedRatePair R S s v)
    (fun z => (gaussianWeight_pos z).le) (integrable_shiftedRatePair hQ S hS s v)
    (integrable_shiftedRatePair hR S hS s v) (integrable_gaussianWeight.mul_const _)
    (fun z => pPairBound Q R S hq hr hd z)
  simpa only [pSlice, integral_mul_const] using h

private theorem pSidesIntegrable {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) :
    gaussianBochnerIntegrable (fun v : ℝ => gaussianParentTimeWeight v •
      (pSide Q p (1/4) v - pSide Q p (-1/4) v)) := by
  let F s v := heisenbergTime Q (gaussianModularAt Q (gaussianRateOperator Q p) s) v
  have h s : gaussianBochnerIntegrable (fun v => gaussianParentTimeWeight v • F s v) :=
    integrable_gaussianParentTimeWeight_heisenbergTime hQ _
  have he (s v : ℝ) : pSide Q p s v = F s v := (gaussianModularAt_rate_realTime hQ p hp s v).symm
  simp_rw [he, smul_sub]
  exact (h (1/4)).sub (h (-1/4))

private theorem pSideBound {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) {v s b d : ℝ}
    (hq : ∀ a z, ‖pEmbed (heisenbergTime Q (gaussianJump Q (p a) z) v)‖ ≤ b)
    (hr : ∀ a z, ‖pEmbed (heisenbergTime R (gaussianJump R (p a) z) v)‖ ≤ b)
    (hd : ∀ a z, ‖pEmbed (heisenbergTime Q (gaussianJump Q (p a) z) v -
      heisenbergTime R (gaussianJump R (p a) z) v)‖ ≤ d) :
    ‖pEmbed (pSide Q p s v - pSide R p s v)‖ ≤
      (Fintype.card ι : ℝ) * ((∫ z : ℝ, gaussianWeight z) * (Real.exp (2*s^2)*(2*b*d))) := by
  simp only [pSide, ← Finset.sum_sub_distrib, map_sum]
  apply (norm_sum_le _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => pSliceBound hQ hR (p a) (hp a) (s := s) (hq a) (hr a) (hd a))

private theorem pCoherentComparison {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) {b c x ν θ : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hle : θ ≤ 1) (hv : θ*ν < 2*Real.pi)
    (hq : ∀ a v z, ‖pEmbed (heisenbergTime Q (gaussianJump Q (p a) z) v)‖ ≤ b)
    (hr : ∀ a v z, ‖pEmbed (heisenbergTime R (gaussianJump R (p a) z) v)‖ ≤ b)
    (hd : ∀ a v z, ‖pEmbed (heisenbergTime Q (gaussianJump Q (p a) z) v -
      heisenbergTime R (gaussianJump R (p a) z) v)‖ ≤ c * min 1 (Real.exp (-x+ν*|v|))) :
    ‖pEmbed (gaussianCoherent hQ p - gaussianCoherent hR p)‖ ≤
      ((Fintype.card ι : ℝ)*(∫ z : ℝ, gaussianWeight z)*Real.exp (1/8)*(2*b*c)) *
      (∫ v : ℝ, 2*Real.exp (-(2*Real.pi-θ*ν)*|v|)) * Real.exp (-θ*x) := by
  let m (v : ℝ) := min 1 (Real.exp (-x+ν*|v|))
  let A := (Fintype.card ι : ℝ)*(∫ z : ℝ, gaussianWeight z)*Real.exp (1/8)*(2*b*c)
  have hW : 0 ≤ ∫ z : ℝ, gaussianWeight z := integral_nonneg fun z => (gaussianWeight_pos z).le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm (v : ℝ) : 0 ≤ m v := le_min zero_le_one (Real.exp_pos _).le
  have hi : Integrable (fun v : ℝ => gaussianParentTimeWeight v * m v) := by
    apply integrable_gaussianParentTimeWeight.mono'
    · have hw : Continuous gaussianParentTimeWeight := by
        unfold gaussianParentTimeWeight
        exact (Real.continuous_cosh.comp (by fun_prop)).inv₀ (fun _ => (Real.cosh_pos _).ne')
      exact (hw.mul (by dsimp [m]; fun_prop)).aestronglyMeasurable
    · exact ae_of_all _ (fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianParentTimeWeight_pos _).le (hm v))]
        exact mul_le_of_le_one_right (gaussianParentTimeWeight_pos _).le (min_le_left _ _))
  let F (H : Matrix n n ℂ) (v : ℝ) := pSide H p (1/4) v - pSide H p (-1/4) v
  have hbd (v : ℝ) (s : ℝ) (hs : 2*s^2 = 1/8) :
      ‖pEmbed (pSide Q p s v - pSide R p s v)‖ ≤ A*m v := by
    apply (pSideBound hQ hR p hp (fun a => hq a v) (fun a => hr a v) (fun a => hd a v)).trans_eq
    dsimp only [A,m]
    rw [hs]
    ring
  have bound v : ‖pEmbed (F Q v - F R v)‖ ≤ 2*A*m v := by
    have he : F Q v - F R v = (pSide Q p (1/4) v - pSide R p (1/4) v) -
      (pSide Q p (-1/4) v - pSide R p (-1/4) v) := by dsimp [F]; abel
    rw [he,map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (hbd _ _ (by norm_num)) (hbd _ _ (by norm_num))).trans_eq (by ring))
  have hei (v : ℝ) : gaussianParentTimeWeight v * (2*A*m v) =
      (gaussianParentTimeWeight v * m v)*(2*A) := by ring
  have hh := pIntegral gaussianParentTimeWeight (fun v => 2*A*m v) (F Q) (F R)
    (fun v => (gaussianParentTimeWeight_pos v).le) (pSidesIntegrable hQ p hp)
    (pSidesIntegrable hR p hp) (by simpa only [hei] using hi.mul_const (2*A)) bound
  have hex := gaussianParentTime_cut_envelope (x := x) hθ hle hv
  rw [gaussianCoherent_realTime_shifted_integral hQ p hp, gaussianCoherent_realTime_shifted_integral hR p hp,
    ← smul_sub,map_smul,norm_smul,norm_div,Complex.norm_I,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left hh (by norm_num)).trans
  simp_rw [hei, integral_mul_const]
  change 1/2 * ((∫ v : ℝ, gaussianParentTimeWeight v * m v)*(2*A)) ≤ _
  calc
    _ = A * ∫ v : ℝ, gaussianParentTimeWeight v * m v := by ring
    _ ≤ A * ((∫ v : ℝ, 2*Real.exp (-(2*Real.pi-θ*ν)*|v|))*Real.exp (-θ*x)) :=
      mul_le_mul_of_nonneg_left hex hA
    _ = _ := by dsimp only [A]; ring

end Integrals
section Physical
open scoped Matrix.Norms.L2Operator

/-- The original, noncommuting Gaussian coherent correction has an exponentially
accurate physical-space cut, uniformly in lattice size and boundary choice. -/
theorem tfimCoherent_cut_exp (K g : ℝ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ),
    0 < r →
    let p := fun a : Fin 3 => pauliProposals L (x,a)
    let H := hamiltonian_isHermitian L b K g
    let R := isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
    ‖gaussianCoherent H p - gaussianCoherent R p‖ ≤ C*Real.exp (-θ*((r:ℝ)-1)) := by
  let M := max |K| |g|
  let D := 2+10*M
  let ν := 1+20*M*Real.exp 1
  let θ := Real.pi/(Real.pi+ν)
  let B := ‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
  let C₀ := ‖(gaussianNormalization : ℂ)‖ * D * ∫ t : ℝ, Real.exp (-t^2)*Real.exp (ν*|t|)
  let W := ∫ z : ℝ, gaussianWeight z
  let U := ∫ v : ℝ, 2*Real.exp (-(2*Real.pi-θ*ν)*|v|)
  have hM : 0 ≤ M := (abs_nonneg K).trans (le_max_left _ _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hC : 0 ≤ C₀ := mul_nonneg (mul_nonneg (norm_nonneg _) hD)
    (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hW : 0 ≤ W := integral_nonneg fun _ => (gaussianWeight_pos _).le
  have hU : 0 ≤ U := integral_nonneg fun _ => by positivity
  have hden := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hθ : 0 < θ := div_pos Real.pi_pos hden
  have hle : θ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hv : θ*ν < 2*Real.pi := by
    change Real.pi / (Real.pi+ν) * ν < _
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hν]
  refine ⟨θ,3*W*Real.exp (1/8)*(2*B*C₀)*U,hθ,hle,by positivity,?_⟩
  intro L b x r hr
  let p := fun a : Fin 3 => pauliProposals L (x,a)
  let Q := hamiltonian L b K g
  let R := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
  let hQ : Q.IsHermitian := hamiltonian_isHermitian L b K g
  let hR : R.IsHermitian := isHermitian_spinInteriorHamiltonian _ _ _ _
  have hF (a : Fin 3) := gaussianFiltered_cut_bounds hQ hR (p a) hD hν
    (tfim_pauli_realTimeCut_ball L b K g x r hr a)
  have hs (a : Fin 3) : ‖(gaussianNormalization : ℂ)‖*‖p a‖*(∫ t : ℝ, Real.exp (-t^2)) ≤ B := by
    dsimp only [B]; grw [show ‖p a‖ ≤ 1 from norm_pauliProposals_spectral_le L x a, mul_one]
  have hh := pCoherentComparison hQ hR p (fun a => pauliProposals_isHermitian L _) hB hC hθ.le hle hv
    (fun a v z => ((hF a).2.2.1 v z).trans (hs a))
    (fun a v z => ((hF a).2.2.2.1 v z).trans (hs a))
    (fun a v z => (hF a).2.2.2.2 v z)
  change ‖pEmbed (gaussianCoherent hQ p - gaussianCoherent hR p)‖ ≤ _
  simpa only [Fintype.card_fin, Nat.cast_ofNat, W,U,p] using hh

/-- Complete physical site-generator cut: coherent and dissipative contributions
both decay, for open and periodic boxes, in the induced spectral operator norm. -/
theorem tfimSitePhysical_generator_cut_exp (K g : ℝ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ),
    0 < r →
    let p := fun a : Fin 3 => pauliProposals L (x,a)
    let H := hamiltonian_isHermitian L b K g
    let R := isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
    ‖(gaussianHeisenbergLinearMap H p).toContinuousLinearMap -
      (gaussianHeisenbergLinearMap R p).toContinuousLinearMap‖ ≤
      C*Real.exp (-θ*((r:ℝ)-1)) := by
  obtain ⟨C₁,hC₁,h₁⟩ := tfimSitePhysical_generator_cut_modulo_coherent K g
  obtain ⟨θ,C₂,hθ,hle,hC₂,h₂⟩ := tfimCoherent_cut_exp K g
  refine ⟨θ,2*C₂+C₁,hθ,hle,by positivity,?_⟩
  intro L b x r hr
  have hh := h₁ L b x r hr
  have hc := h₂ L b x r hr
  have hx : 0 ≤ (r : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hr : (1:ℝ) ≤ (r:ℝ))
  have he : Real.exp (-((r:ℝ)-1)) ≤ Real.exp (-θ*((r:ℝ)-1)) := by
    apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg (sub_nonneg.mpr hle) hx]
  apply hh.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num))
    (mul_le_mul_of_nonneg_left he hC₁)).trans_eq (by ring)

end Physical
end TFIMCKG
