module

public import TFIMCKG.Gaussian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Tactic.NoncommRing

/-! # Comparing full and cut real-time Heisenberg evolutions

A finite-dimensional Duhamel estimate, in the spectral operator norm, for the
literal Heisenberg evolution entering the Gaussian CKG sampler. We interpolate
from the full to the cut dynamics by flowing for times `T-s` and `s`.
This is the standard interaction-picture argument; see also
LionSR/QICLean, `ManyBody/Dynamics/TruncatedEvolution.lean`,
revision `d30857a2eaf26f5fbc762ff1d17f30f0896c473a`.
No Lieb–Robinson inequality is assumed in the differentiation identity. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator Interval

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev Mat (n : Type*) := Matrix n n ℂ

/-- The unitary orbit factor, with a real scalar parameter. -/
private def cutProp (H : Mat n) (t : ℝ) : Mat n :=
  NormedSpace.exp (t • (Complex.I • H))

private theorem cutProp_eq (H : Mat n) (t : ℝ) :
    cutProp H t = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
  unfold cutProp
  congr 1
  rw [← Complex.coe_smul t, smul_smul, mul_comm]

private theorem cutEvolution_eq (H A : Mat n) (t : ℝ) :
    heisenbergTime H A t = cutProp H t * A * cutProp H (-t) := by
  simp [heisenbergTime, cutProp_eq]

private theorem cutProp_deriv (H : Mat n) (t : ℝ) :
    HasDerivAt (cutProp H) (cutProp H t * (Complex.I • H)) t :=
  hasDerivAt_exp_smul_const (Complex.I • H) t

private theorem cutProp_deriv' (H : Mat n) (t : ℝ) :
    HasDerivAt (cutProp H) ((Complex.I • H) * cutProp H t) t :=
  hasDerivAt_exp_smul_const' (Complex.I • H) t

private theorem cutProp_unitary (H : Mat n) (hH : H.IsHermitian) (t : ℝ) :
    cutProp H t ∈ unitary (Mat n) := by
  rw [cutProp_eq]
  apply Matrix.mem_unitaryGroup_iff'.mpr
  exact heisenbergExp_conjTranspose_mul H hH t

theorem norm_heisenbergTime_spectral (H A : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    ‖heisenbergTime H A t‖ = ‖A‖ := by
  rw [cutEvolution_eq, CStarRing.norm_mul_mem_unitary _ (cutProp_unitary H hH (-t)),
    CStarRing.norm_mem_unitary_mul _ (cutProp_unitary H hH t)]

/-- The real-time Heisenberg equation, for the actual exponential dynamics.
Hermiticity is not required for this algebraic identity. -/
theorem hasDerivAt_heisenbergTime_cut (K A : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (heisenbergTime K A)
      (Complex.I • (K * heisenbergTime K A s - heisenbergTime K A s * K)) s := by
  have hminus := (cutProp_deriv K (-s)).scomp s (hasDerivAt_neg s)
  simp only [Function.comp_def, neg_smul, one_smul] at hminus
  have h := ((cutProp_deriv' K s).mul_const A).mul hminus
  change HasDerivAt (fun u => cutProp K u * A * cutProp K (-u)) _ s at h
  rw [show heisenbergTime K A = (fun u => cutProp K u * A * cutProp K (-u)) by
    funext u; exact cutEvolution_eq K A u]
  simpa only [smul_mul_assoc, mul_smul_comm, mul_neg, sub_eq_add_neg, smul_add, smul_neg,
    mul_assoc] using h

/-- Exact interaction-picture derivative. Only the missing interactions `K-H` occur. -/
theorem hasDerivAt_realTimeCut_path (H K A : Matrix n n ℂ) (T s : ℝ) :
    HasDerivAt (fun u : ℝ => heisenbergTime H (heisenbergTime K A u) (T-u))
      (heisenbergTime H (Complex.I •
        ((K-H) * heisenbergTime K A s - heisenbergTime K A s * (K-H))) (T-s)) s := by
  have hL := (cutProp_deriv H (T-s)).scomp s ((hasDerivAt_const s T).sub (hasDerivAt_id s))
  have hR := (cutProp_deriv' H (-(T-s))).scomp s
    (((hasDerivAt_const s T).sub (hasDerivAt_id s)).neg)
  simp only [Function.comp_def, zero_sub, neg_smul, neg_neg, one_smul] at hL hR
  have h := (hL.mul (hasDerivAt_heisenbergTime_cut K A s)).mul hR
  rw [show (fun u : ℝ => heisenbergTime H (heisenbergTime K A u) (T-u)) =
        (fun u : ℝ => cutProp H (T-u) * heisenbergTime K A u * cutProp H (-(T-u))) by
      funext u; exact cutEvolution_eq H (heisenbergTime K A u) (T-u)]
  rw [cutEvolution_eq]
  convert h using 1 <;> simp only [Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, id_eq, sub_mul,
    mul_sub, smul_sub, add_mul, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] <;> abel

/-- Spectral operator-norm Duhamel estimate for nonnegative times. The right
side is the integral of an explicit commutator envelope, rather than a norm
of the omitted Hamiltonian. Only the outer evolution needs to be isometric. -/
theorem norm_realTimeCut_sub_le_integral (H K A : Matrix n n ℂ) (hH : H.IsHermitian)
    {T : ℝ} (hT : 0 ≤ T) (B : ℝ → ℝ) (hB : IntervalIntegrable B volume 0 T)
    (hcomm : ∀ s ∈ Ioo 0 T, ‖(K-H)*heisenbergTime K A s - heisenbergTime K A s*(K-H)‖ ≤ B s) :
    ‖heisenbergTime H A T - heisenbergTime K A T‖ ≤ ∫ s in (0:ℝ)..T, B s := by
  let F : ℝ → Mat n := fun s => heisenbergTime H (heisenbergTime K A s) (T-s)
  have dh (s : ℝ) := hasDerivAt_realTimeCut_path H K A T s
  have hbound : ‖F T - F 0‖ ≤ ∫ s in (0:ℝ)..T, B s := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le hT
    · exact (continuous_iff_continuousAt.mpr fun s => (dh s).continuousAt).continuousOn
    · exact fun s _ => (dh s).differentiableAt.differentiableWithinAt
    · filter_upwards [] with s hs
      rw [(dh s).deriv, norm_heisenbergTime_spectral _ _ hH, norm_smul, Complex.norm_I, one_mul]
      exact hcomm s hs
    · exact hB
  simpa [F, norm_sub_rev (heisenbergTime K A T) (heisenbergTime H A T)] using hbound

/-- Hamiltonian terms commuting with both the initial observable and the entire
cut Hamiltonian make *zero* contribution to the Duhamel commutator, at all
times. E.g. terms strictly outside a supported cut ball have this property. -/
theorem commute_heisenbergTime_of_commute {D K A : Matrix n n ℂ}
    (hK : Commute D K) (hA : Commute D A) (s : ℝ) : Commute D (heisenbergTime K A s) := by
  unfold heisenbergTime
  exact ((hK.smul_right _).exp_right.mul_right hA).mul_right (hK.smul_right _).exp_right

/-- Cut decomposition by named interaction terms: terms in `far` commute
with the cut Hamiltonian and initial observable; the integrand sums only estimates
for terms crossing the cut. No bound on the total number or norm of far terms
enters the conclusion. The remaining hypothesis is a *dynamical* commutator
estimate for the explicitly specified boundary interactions. -/
theorem norm_realTimeCut_sub_le_boundary {ι : Type*}
    (H K A : Matrix n n ℂ) (hH : H.IsHermitian) (near far : Finset ι)
    (D : ι → Matrix n n ℂ)
    (hsplit : H - K = (∑ i ∈ near, D i) + ∑ i ∈ far, D i)
    (hfarK : ∀ i ∈ far, Commute (D i) K) (hfarA : ∀ i ∈ far, Commute (D i) A)
    {T : ℝ} (hT : 0 ≤ T) (B : ι → ℝ → ℝ)
    (hB : IntervalIntegrable (fun s => ∑ i ∈ near, B i s) volume 0 T)
    (hnear : ∀ i ∈ near, ∀ s ∈ Ioo 0 T,
      ‖D i * heisenbergTime K A s - heisenbergTime K A s * D i‖ ≤ B i s) :
    ‖heisenbergTime H A T - heisenbergTime K A T‖ ≤ ∫ s in (0:ℝ)..T, ∑ i ∈ near, B i s := by
  classical
  apply norm_realTimeCut_sub_le_integral H K A hH hT _ hB
  intro s hs
  let E := heisenbergTime K A s
  change ‖(K-H)*E - E*(K-H)‖ ≤ _
  have hz : ∀ i ∈ far, D i * E - E * D i = 0 := fun i hi =>
    sub_eq_zero.mpr (commute_heisenbergTime_of_commute (hfarK i hi) (hfarA i hi) s).eq
  have hsum : (H-K)*E - E*(H-K) = ∑ i ∈ near, (D i * E - E * D i) := by
    rw [hsplit, add_mul, mul_add, add_sub_add_comm, Finset.sum_mul, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_eq_zero hz, add_zero]
  have hrev : (K-H)*E - E*(K-H) = -((H-K)*E - E*(H-K)) := by
    rw [← neg_sub (H) K, neg_mul, mul_neg, neg_sub_neg, neg_sub]
  rw [hrev, norm_neg, hsum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hnear i hi s hs)

/-- An all-real-time bound for uniform light-cone estimates used before the
Gaussian time integration. The hypothesis is needed only between zero and `T`. -/
theorem norm_realTimeCut_sub_le_abs_mul (H K A : Matrix n n ℂ) (hH : H.IsHermitian)
    (T C : ℝ) (hbound : ∀ s ∈ uIcc 0 T,
      ‖(K-H)*heisenbergTime K A s - heisenbergTime K A s*(K-H)‖ ≤ C) :
    ‖heisenbergTime H A T - heisenbergTime K A T‖ ≤ |T| * C := by
  have dh (s : ℝ) := hasDerivAt_realTimeCut_path H K A T s
  have h := (convex_Icc (𝕜 := ℝ) (min 0 T) (max 0 T)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (dh s).hasDerivWithinAt)
    (fun s hs => by rw [norm_heisenbergTime_spectral _ _ hH, norm_smul, Complex.norm_I, one_mul];
                    exact hbound s hs)
    (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 T) (right_mem_uIcc : T ∈ uIcc 0 T)
  simpa [norm_sub_rev (heisenbergTime K A T) (heisenbergTime H A T), Real.norm_eq_abs,
    mul_comm C] using h

end TFIMCKG
