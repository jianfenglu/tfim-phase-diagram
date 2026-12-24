module
public import TFIMCKG.SpinMagneticEnergy
public import TFIMCKG.OrderedGapIdentity
public import TFIMCKG.MagneticCenter

/-! # The magnetization variational test for the actual Gaussian sampler
The uniform extensive energy bound holds for all finite physical parameters.
Its denominator is the genuine Gibbs trace of the squared longitudinal
magnetization, not a conditional scalar susceptibility.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix InnerProductSpace BigOperators ComplexOrder
local notation "act" => Matrix.toEuclideanCLM (𝕜 := ℂ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total longitudinal magnetization. -/
def totalMagnetization (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (SpinConfig ι) (SpinConfig ι) ℂ := ∑ i : ι, pauliZ i

theorem totalMagnetization_isHermitian : (totalMagnetization ι).IsHermitian := by
  change (∑ i : ι, pauliZ i)ᴴ = _
  simp [Matrix.conjTranspose_sum,pauliZ_conjTranspose,totalMagnetization]

theorem orderedMagneticSign_swap_apply {Q : SpinCutMatrix ι} (hQ : Q.IsHermitian) (i : ι) :
    orderedVectorSwap (act (orderedMagneticSign i) (orderedGibbsVector Q hQ)) =
      gaussianVectorizeEquiv _ (pauliZ i * gibbsSqrt Q hQ) := by
  have he : pauliZ i = Matrix.diagonal (fun s => ((spin (s i)):ℂ)) := by
    ext t s; by_cases h : t=s <;> simp [pauliZ,h]
  rw [he]
  apply WithLp.ofLp_injective; funext u
  change (WithLp.ofLp (act (witnessLeft (fun s => spin (s i))) (orderedGibbsVector Q hQ))) (u.2,u.1) =
    (Matrix.diagonal (fun s : SpinConfig ι => ((spin (s i)):ℂ)) * gibbsSqrt Q hQ) u.2 u.1
  rw [Matrix.ofLp_toEuclideanCLM,witnessLeft,Matrix.mulVec_diagonal,Matrix.diagonal_mul]; rfl

/-- The equal-time product bound is valid without dividing by the denominator,
so it also directly covers cases in which only a lower bound on that
denominator is known. -/
theorem tfimGaussian_KMSGap_mul_magnetic_second_moment_le (K g : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (b : Boundary), 0 < L →
      tfimGaussianKMSGap L b K g *
        ((gibbsState _ (hamiltonian_isHermitian L b K g) * (totalMagnetization (Site L))^2).trace).re
        ≤ C*(L:ℝ)^2 := by
  obtain ⟨C,hC,hEn⟩ := tfimSiteParent_magnetic_energy_uniform K g
  refine ⟨C,hC,?_⟩
  intro L b hL
  let hQ := hamiltonian_isHermitian L b K g
  let Ω := orderedGibbsVector _ hQ
  let v (i : Site L) := act (orderedMagneticSign i) Ω
  let W := ∑ i : Site L, v i
  let S := orderedVectorSwap (ι := Site L)
  let Y (i : Site L) := gaussianVectorizeEquiv _ (pauliZ i * gibbsSqrt _ hQ)
  have hSW : S W = ∑ i : Site L, Y i := by
    change S (∑ i, v i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => orderedMagneticSign_swap_apply hQ i
  have hcent : inner ℂ (tfimGaussianGibbsVector L b K g) (S W) = 0 := by
    rw [hSW, inner_sum]
    exact Finset.sum_eq_zero fun i _ => tfimGaussianGibbsVector_inner_magnetic_left_zero L b K g i
  have hvar : ‖S W‖^2 = ((gibbsState _ hQ * (totalMagnetization (Site L))^2).trace).re := by
    let M := totalMagnetization (Site L)
    let R := gibbsSqrt _ hQ
    have hM : M.IsHermitian := totalMagnetization_isHermitian
    have hR : R.IsHermitian := (gibbsSqrt_posDef _ hQ).isHermitian
    have hy : ∑ i, Y i = gaussianVectorizeEquiv _ (M * R) := by
      change _ = gaussianVectorizeEquiv _ ((∑ i : Site L, pauliZ i) * R)
      rw [Matrix.sum_mul,map_sum]
    rw [hSW,hy,norm_sq_eq_re_inner (𝕜 := ℂ),gaussianVectorize_inner,gaussianHSPairing,
      Matrix.conjTranspose_mul,hM.eq,hR.eq]
    change ((R*M*(M*R)).trace).re = _
    have hc : (R*M*(M*R)).trace = (R*R*(M*M)).trace := by
      calc
        _ = ((R*M*M)*R).trace := by simp only [mul_assoc]
        _ = (R*(R*M*M)).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [mul_assoc]
    rw [hc,show R*R = _ from gibbsSqrt_mul_self _ hQ,pow_two]
  let T := tfimGaussianVectorGenerator L b K g
  let P := orderedGaussianParentMatrix hQ (pauliProposals L)
  let G (i : Site L) := orderedParentCoordinateEquiv (tfimSiteParent L b K g i)
  have hP : ∑ i, G i = P := by simp only [G, ← map_sum, sum_tfimSiteParent]; rfl
  have hAct : S (act P W) = -T (S W) := by
    change orderedVectorSwap (act (orderedPairSwap _) W) = _
    rw [orderedVectorSwap_act, StarAlgEquiv.apply_symm_apply]
    rfl
  have hfull : -(inner ℂ (S W) (T (S W))).re =
      ∑ i : Site L, (inner ℂ W (act (G i) W)).re := by
    have hw : act P W = ∑ i, act (G i) W := by
      rw [← hP, map_sum (act) G Finset.univ]
      exact sum_apply _ _ _
    rw [← Complex.neg_re, ← inner_neg_right, ← hAct, S.inner_map_map, hw, inner_sum, Complex.re_sum]
  have hgap := (tfimGaussianKMSGap_characterization L b K g hL).2.2.1 (S W) hcent
  change _ ≤ -(inner ℂ (S W) (T (S W))).re at hgap
  rw [hvar,hfull] at hgap
  calc
    _ ≤ ∑ i : Site L, (inner ℂ W (act (G i) W)).re := hgap
    _ ≤ ∑ _ : Site L, C := Finset.sum_le_sum fun i _ => hEn L b i
    _ = C*(L:ℝ)^2 := by simp [mul_comm,pow_two]
end TFIMCKG
