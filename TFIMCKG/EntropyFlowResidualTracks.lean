module
public import TFIMCKG.EntropyFlowPhysicalKraus
public import TFIMCKG.ExteriorSourceSuperposition
/-! Exact Gibbs-vector tracking for the actual entropy commutators plus
the odd-Bohr correction; the scale sum uses the *ordered* residual
channel telescope, not the dyadic transport for U. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def entropyFlowCenter {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (X : Matrix n n ℂ) :
    Matrix n n ℂ :=
  X-(((gibbsDensity Q hQ).matrix*X).trace.re:ℂ) • (1:Matrix n n ℂ)

theorem entropyFlowCenter_hermitian {Q X : Matrix n n ℂ} (hQ : Q.IsHermitian) (hX : X.IsHermitian) :
    (entropyFlowCenter hQ X).IsHermitian := by
  unfold entropyFlowCenter
  exact hX.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))

theorem entropyFlowRegion_residual_hasSum_on_root {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (Φ : ℕ→(Matrix n n ℂ→L[ℂ] Matrix n n ℂ)) (hΦ : ∀ j,Φ j 1=1)
    (o : Matrix n n ℂ)
    (hSeries : HasSum (fun j=>let O := regionalResidualIterate (fun j=>Φ j) o j; O-Φ j O) o) :
    let Ω := gibbsSqrt Q hQ
    let R := gibbsFourthRoot Q hQ
    HasSum (fun j=>entropyFlowRegionalStep hQ (Φ j) (regionalResidualIterate (fun j=>Φ j) o j) Ω)
      ((-1/2:ℂ) • (R*o*R)) := by
  intro Ω R
  let O j := regionalResidualIterate (fun j=>Φ j) o j
  have he (j : ℕ) :
      entropyFlowRegionalStep hQ (Φ j) (O j) Ω=(-1/2:ℂ) • (R*(O j-Φ j (O j))*R) := by
    rw [entropyFlowRegionalStep_on_root hQ (Φ j) (hΦ j)]
    have hh : Φ j (O j)-O j=-(O j-Φ j (O j)) := by abel
    rw [hh,Matrix.mul_neg,Matrix.neg_mul,smul_neg,←neg_smul]
    norm_num
    rfl
  change HasSum (fun j=>entropyFlowRegionalStep hQ (Φ j) (O j) Ω) ((-1/2:ℂ) • (R*o*R))
  have hh := (((hSeries.mul_left R).mul_right R).const_smul (-1/2:ℂ))
  have hF : (fun j=>entropyFlowRegionalStep hQ (Φ j) (O j) Ω)=
      (fun j=>(-1/2:ℂ) • (R*(O j-Φ j (O j))*R)) := funext he
  rw [hF]
  exact hh

theorem entropyFlowRootDerivative_split {j : Type*} [Fintype j]
    (Q : ℝ→Matrix n n ℂ) (hQ : ∀t,(Q t).IsHermitian) (X : j→Matrix n n ℂ)
    (s : ℝ) (h : HasDerivAt Q (∑ k,X k) s) :
    let Ω := gibbsSqrt (Q s) (hQ s)
    let R := gibbsFourthRoot (Q s) (hQ s)
    let W := entropyFlowRotation (hQ s) (∑ k,X k)
    let v := (∑ k,(-1/2:ℂ) • (R*entropyFlowCenter (hQ s) (X k)*R))+
      (W*Ω-Ω*W)
    HasDerivAt (fun t=>gaussianVectorizeEquiv n (gibbsSqrt (Q t) (hQ t)))
      (gaussianVectorizeEquiv n v) s := by
  intro Ω R W v
  have h' := exterior_gibbs_vector_path_hasDerivAt Q hQ (∑ k,X k) s h
  rw [exterior_normalized_source_apply_gibbs,
    entropyFlow_rotation_corrects_QBP (hQ s) (∑ k,X k)] at h'
  have hc : entropyFlowCenter (hQ s) (∑ k,X k)=∑ k,entropyFlowCenter (hQ s) (X k) := by
    unfold entropyFlowCenter
    rw [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum,Complex.ofReal_sum,Finset.sum_smul,
      Finset.sum_sub_distrib]
  have he : (-1/2:ℝ) • (R*entropyFlowCenter (hQ s) (∑ k,X k)*R)=
      ∑ k,(-1/2:ℂ) • (R*entropyFlowCenter (hQ s) (X k)*R) := by
    rw [hc,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [←Complex.coe_smul]
    norm_num
  change HasDerivAt _ (gaussianVectorizeEquiv n
    ((-1/2:ℝ) • (R*entropyFlowCenter (hQ s) (∑ k,X k)*R)+(W*Ω-Ω*W))) s at h'
  rw [he] at h'
  exact h'

/-- Exact candidate vector field from arbitrary physical residual channels.
The cancellation uses only the checked residual decomposition per source.
No locality of the entropy rotation, uniform time regularity, or tilted
defect is concluded by a Gibbs-vector identity. -/
theorem entropyFlow_corrected_tracks_root {j : Type*} [Fintype j]
    (Q : ℝ→Matrix n n ℂ) (hQ : ∀t,(Q t).IsHermitian) (X : j→Matrix n n ℂ)
    (s : ℝ) (h : HasDerivAt Q (∑ k,X k) s)
    (Φ : j→ℕ→(Matrix n n ℂ→L[ℂ] Matrix n n ℂ)) (hΦ : ∀ k a,Φ k a 1=1)
    (hSeries : ∀ k,
      let o := entropyFlowCenter (hQ s) (X k)
      HasSum (fun a=>let O := regionalResidualIterate (fun a=>Φ k a) o a; O-Φ k a O) o) :
    let Ω := gibbsSqrt (Q s) (hQ s)
    let W := entropyFlowRotation (hQ s) (∑ k,X k)
    let TΩ := (∑ k,∑' a, entropyFlowRegionalStep (hQ s) (Φ k a)
      (regionalResidualIterate (fun a=>Φ k a) (entropyFlowCenter (hQ s) (X k)) a) Ω)
      +(W*Ω-Ω*W)
    HasDerivAt (fun t=>gaussianVectorizeEquiv n (gibbsSqrt (Q t) (hQ t)))
      (gaussianVectorizeEquiv n TΩ) s := by
  intro Ω W TΩ
  have hh (k : j) := (entropyFlowRegion_residual_hasSum_on_root (hQ s) (Φ k) (hΦ k)
    (entropyFlowCenter (hQ s) (X k)) (hSeries k)).tsum_eq
  have hT : TΩ = (∑ k,(-1/2:ℂ) •
      (gibbsFourthRoot (Q s) (hQ s)*entropyFlowCenter (hQ s) (X k)*gibbsFourthRoot (Q s) (hQ s)))+
      (W*Ω-Ω*W) := by
    unfold TΩ
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact hh k
  rw [hT]
  exact entropyFlowRootDerivative_split Q hQ X s h

end TFIMCKG
