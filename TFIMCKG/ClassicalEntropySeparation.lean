module
public import TFIMCKG.MonomialEntropyProduction
public import TFIMCKG.ClassicalDiagonalMLSI

/-! Frequency integration of the monomial jump comparison. Separating the
physical X and Y terms leaves the full Z dephasing budget available, even
though these diagonal inputs cost zero Z production. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private def entropyProductionPair (ρ σ : FaithfulDensityMatrix n) : Matrix n n ℂ →L[ℝ] ℝ :=
  -Complex.reCLM.comp (((Matrix.traceLinearMap n ℂ ℂ).comp
    (LinearMap.mulRight ℂ (matrixLog ρ.matrix ρ.posDef-matrixLog σ.matrix σ.posDef))).toContinuousLinearMap.restrictScalars ℝ)

def gaussianJumpEntropyIntegral (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (ρ : FaithfulDensityMatrix n) : ℝ :=
  ∫ z : ℝ, gaussianWeight z*jumpEntropyProduction (gaussianJump Q S z) ρ (gibbsDensity Q hQ)

private theorem entropy_integrand_eq (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (ρ : FaithfulDensityMatrix n) (z : ℝ) :
    entropyProductionPair ρ (gibbsDensity Q hQ) (gaussianWeight z •
      monoJumpDissipator (gaussianJump Q S z) ρ.matrix) =
    gaussianWeight z*jumpEntropyProduction (gaussianJump Q S z) ρ (gibbsDensity Q hQ) := by
  rw [map_smul]; rfl

private theorem entropy_jump_integrable (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (ρ : FaithfulDensityMatrix n) :
    Integrable (fun z : ℝ => gaussianWeight z*jumpEntropyProduction (gaussianJump Q S z) ρ (gibbsDensity Q hQ)) := by
  have hi := (entropyProductionPair ρ (gibbsDensity Q hQ)).integrable_comp
    (integrable_weighted_gaussianJump hQ S (fun J => monoJumpDissipator J ρ.matrix) (by unfold monoJumpDissipator; fun_prop))
  exact hi.congr (ae_of_all _ (fun z => entropy_integrand_eq Q hQ S ρ z))

theorem gaussianEntropyProduction_sum_of_coherent_zero {κ : Type*} [Fintype κ]
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (S : κ → Matrix n n ℂ) (ρ : FaithfulDensityMatrix n)
    (h0 : gaussianCoherent hQ S = 0) :
    gaussianEntropyProduction hQ S ρ=∑ a,gaussianJumpEntropyIntegral Q hQ (S a) ρ := by
  let T := entropyProductionPair ρ (gibbsDensity Q hQ)
  change T (gaussianGenerator hQ S ρ.matrix)=_
  unfold gaussianGenerator
  simp only [h0,zero_mul,mul_zero,sub_self,smul_zero,zero_add,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  let F (z : ℝ) := gaussianWeight z • monoJumpDissipator (gaussianJump Q (S a) z) ρ.matrix
  have hf := integrable_weighted_gaussianJump hQ (S a)
    (fun J => monoJumpDissipator J ρ.matrix) (by unfold monoJumpDissipator; fun_prop)
  change T (∫ z : ℝ,F z)=_
  have hcomm : (∫ z, T (F z))=T (∫ z,F z) := T.integral_comp_comm (φ:=F) hf
  rw [←hcomm]
  exact integral_congr_ae (ae_of_all _ (fun z => entropy_integrand_eq Q hQ (S a) ρ z))

theorem gaussianJumpEntropyIntegral_monomial_pinched (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (e : n → ℝ) (hd : Q=Matrix.diagonal (fun i => (e i:ℂ)))
    (p : n → n) (hp : Function.Involutive p) (v : n → ℂ) (ρ : FaithfulDensityMatrix n)
    (q : n → ℝ) (hσ : (gibbsDensity Q hQ).matrix=Matrix.diagonal (fun i => (q i:ℂ))) :
    gaussianJumpEntropyIntegral Q hQ (classicalMonomial p v) (fullPinchDensity ρ) ≤
    gaussianJumpEntropyIntegral Q hQ (classicalMonomial p v) ρ := by
  apply integral_mono (entropy_jump_integrable _ _ _ _) (entropy_jump_integrable _ _ _ _)
  intro z
  dsimp only
  rw [gaussianJump_classicalMonomial_real hQ e hd p v z]
  exact mul_le_mul_of_nonneg_left (monomial_jump_entropy_production p hp _ ρ _ q hσ) (gaussianWeight_pos z).le

theorem tfim_entropy_XYZ_split (L : ℕ) (b : Boundary) (K : ℝ) (ρ : FaithfulDensityMatrix (ClassicalConfiguration L)) :
    let Q:=hamiltonian L b K 0
    let hQ:=hamiltonian_isHermitian L b K 0
    gaussianEntropyProduction hQ (pauliProposals L) ρ =
    (∑ x : Site L, (gaussianJumpEntropyIntegral Q hQ (pauliX x) ρ+
      gaussianJumpEntropyIntegral Q hQ (pauliY x) ρ))+
    ∑ x : Site L, gaussianEntropyProduction hQ (fun _ : Unit => pauliZ x) ρ := by
  intro Q hQ
  rw [gaussianEntropyProduction_sum_of_coherent_zero _ _ _ _ (tfimGaussianCoherent_zero_field L b K),
    Fintype.sum_prod_type,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hc : gaussianCoherent hQ (fun _ : Unit => pauliZ x)=0 := by
    let v (_ : Unit) (s : ClassicalConfiguration L) := (spin (s x):ℂ)
    let p (_ : Unit) : ClassicalConfiguration L → ClassicalConfiguration L := id
    have he : (fun _ : Unit => pauliZ x)=(fun a => classicalMonomial (p a) (v a)) := rfl
    rw [he]
    exact gaussianCoherent_classicalMonomial_zero _ _ (zeroField_hamiltonian_eq_diagonal L b K) p (fun _ _ => rfl) v
  rw [gaussianEntropyProduction_sum_of_coherent_zero _ _ _ _ hc, Fin.sum_univ_three,Fintype.sum_unique]
  rfl

private theorem spinPinch_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι) (ρ : FaithfulDensityMatrix (SpinConfig ι)) :
    spinPinch x (fullPinchDensity ρ)=fullPinchDensity ρ := by
  apply faithfulDensity_eq_of_matrix_eq
  ext s t
  rw [spinPinch_entry]
  by_cases h : s=t
  · subst t; simp
  · simp [fullPinchDensity,Matrix.diagonal_apply_ne _ h]

theorem tfim_entropy_production_separation (L : ℕ) (b : Boundary) (K : ℝ)
    (ρ : FaithfulDensityMatrix (ClassicalConfiguration L)) :
    let hQ:=hamiltonian_isHermitian L b K 0
    gaussianEntropyProduction hQ (pauliProposals L) (fullPinchDensity ρ) +
      2*classicalSingleFlipRate 0*umegakiEntropy ρ (fullPinchDensity ρ) ≤
    gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  intro hQ
  let P:=fullPinchDensity ρ
  let Q:=hamiltonian L b K 0
  have hm (a : Site L × Fin 3) : gaussianJumpEntropyIntegral Q hQ (pauliProposals L a) P ≤
      gaussianJumpEntropyIntegral Q hQ (pauliProposals L a) ρ := by
    rw [pauliProposals_eq_monomial L a]
    exact gaussianJumpEntropyIntegral_monomial_pinched _ _ _ (zeroField_hamiltonian_eq_diagonal L b K)
      _ (classicalProposalPerm_involutive L a) _ ρ _ (classical_gibbs_diag L b K)
  have hz (x : Site L) : gaussianEntropyProduction hQ (fun _ : Unit => pauliZ x) P = 0 := by
    rw [tfim_single_Z_entropy_identity]
    change _*(umegakiEntropy P (spinPinch x P)+umegakiEntropy (spinPinch x P) P)=0
    rw [spinPinch_of_diagonal x ρ]
    simp [P,umegakiEntropy]
  rw [tfim_entropy_XYZ_split L b K,tfim_entropy_XYZ_split L b K]
  change (∑ x : Site L,(gaussianJumpEntropyIntegral Q hQ (pauliX x) P+
    gaussianJumpEntropyIntegral Q hQ (pauliY x) P))+
    (∑ x,gaussianEntropyProduction hQ (fun _ : Unit => pauliZ x) P)+_ ≤ _
  simp only [hz,Finset.sum_const_zero,add_zero]
  exact add_le_add (Finset.sum_le_sum (fun x _ => add_le_add (hm (x,0)) (hm (x,1))))
    (tfim_total_Z_entropy_lower L b K ρ)

end TFIMCKG

