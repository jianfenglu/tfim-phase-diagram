module

public import TFIMCKG.EntropyChoiKraus
public import TFIMCKG.GaussianOperatorIdentity
public import TFIMCKG.OrderedTrotterLimit

/-! Finite-dimensional completely positive gain for the literal Gaussian observable
generator, including every finite regional proposal family. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

section PhysicalIntegral
open scoped Matrix.Norms.Operator

private abbrev normInt {V : Type*} [NormedAddCommGroup V] (f : ℝ → V) := Integrable f

private theorem gainIntegrable {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S A : Matrix n n ℂ) :
    normInt fun z : ℝ => gaussianWeight z • ((gaussianJump Q S z)ᴴ * A * gaussianJump Q S z) :=
  integrable_weighted_gaussianJump hQ S (fun J => Jᴴ * A * J) (by fun_prop)

/-- The exact, complex-linear Gaussian gain, without a frequency discretization. -/
def gaussianRegionalGainMap {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := gaussianObservableGain Q p
  map_add' A B := by
    unfold gaussianObservableGain
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
    simp_rw [integral_add (gainIntegrable hQ _ A) (gainIntegrable hQ _ B)]
    rw [Finset.sum_add_distrib]
  map_smul' c A := by
    unfold gaussianObservableGain
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
      smul_comm (gaussianWeight _) c, integral_smul, Finset.smul_sum]

private def gainChoiDensity (J : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.vecMulVec (star (fun i : n × n => J i.1 i.2)) (fun i : n × n => J i.1 i.2)

omit [Fintype n] [DecidableEq n] in
private theorem gainChoiDensity_cont : Continuous (gainChoiDensity (n := n)) := by
  apply continuous_matrix
  intro i j
  change Continuous fun J : Matrix n n ℂ => star (J i.1 i.2) * J j.1 j.2
  fun_prop

omit [DecidableEq n] in
private theorem gainChoiDensity_psd (J : Matrix n n ℂ) : (gainChoiDensity J).PosSemidef :=
  Matrix.posSemidef_vecMulVec_star_self _

private theorem gainChoiDensity_entry (J : Matrix n n ℂ) (i j a b : n) :
    (Jᴴ * Matrix.single i j (1 : ℂ) * J) a b = gainChoiDensity J (i,a) (j,b) := by
  rw [mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.single_mul_apply_same, one_mul]
    rfl
  · intro k _ hk
    rw [Matrix.single_mul_apply_of_ne (c := (1 : ℂ)) i j k b hk J, mul_zero]
  · simp

private theorem gainIntegral_entry {m : Type*} [Fintype m] [DecidableEq m]
    (F : ℝ → Matrix m m ℂ) (hF : normInt F) (a b : m) :
    (∫ z, F z) a b = ∫ z, F z a b :=
  ((Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.integral_comp_comm hF).symm

private theorem gainPsdIntegral {m : Type*} [Fintype m] [DecidableEq m]
    (F : ℝ → Matrix m m ℂ) (hF : normInt F) (hp : ∀ z, (F z).PosSemidef) :
    (∫ z, F z).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v => ?_)
  · unfold Matrix.IsHermitian
    rw [conjTranspose_integral_matrix]
    simp_rw [fun z => (hp z).isHermitian.eq]
  · let f : Matrix m m ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => star v ⬝ᵥ (M *ᵥ v)
        map_add' := by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := by simp [Matrix.smul_mulVec, dotProduct_smul] }
    change f.toContinuousLinearMap (∫ z, F z) ≥ 0
    have hid : (∫ z, f (F z)) = f (∫ z, F z) := f.toContinuousLinearMap.integral_comp_comm hF
    exact (integral_nonneg (f := fun z => f (F z)) fun z => (hp z).dotProduct_mulVec_nonneg v).trans_eq hid

/-- At any system size the Choi matrix of the Gaussian gain is a positive
frequency integral of rank-one outer products of the vectorized jumps. -/
theorem gaussianRegionalGain_choi_posSemidef {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) :
    (entropyChoi (gaussianRegionalGainMap hQ p)).PosSemidef := by
  have hi (a : ι) := integrable_weighted_gaussianJump hQ (p a) gainChoiDensity gainChoiDensity_cont
  have hid : entropyChoi (gaussianRegionalGainMap hQ p) =
      ∑ a : ι, ∫ z : ℝ, gaussianWeight z • gainChoiDensity (gaussianJump Q (p a) z) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    change (∑ a : ι, ∫ z : ℝ, gaussianWeight z • ((gaussianJump Q (p a) z)ᴴ *
      Matrix.single i j (1 : ℂ) * gaussianJump Q (p a) z)) x y = _
    rw [Matrix.sum_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [gainIntegral_entry _ (gainIntegrable hQ _ _) x y, gainIntegral_entry (m := n × n) _ (hi a) (i,x) (j,y)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Matrix.smul_apply, gainChoiDensity_entry]
  rw [hid, ← Matrix.nonneg_iff_posSemidef]
  apply Finset.sum_nonneg
  intro a _
  exact (gainPsdIntegral _ (hi a) fun z =>
    (gainChoiDensity_psd _).smul (gaussianWeight_pos z).le).nonneg

/-- The same exact gain has a finite Kraus list, uniformly in the number of
frequencies integrated and irrespective of proposal Hermiticity. -/
theorem gaussianRegionalGain_eq_kraus {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    gaussianObservableGain Q p A =
      entropyKrausChannel (entropyCanonicalKraus (gaussianRegionalGainMap hQ p)) A :=
  entropyChoi_posSemidef_canonical_kraus _ (gaussianRegionalGain_choi_posSemidef hQ p) A


/-- A finite Heisenberg Kraus expansion has positive Choi matrix, in the
same orientation used by the canonical factorization. -/
theorem regionalChoi_positive_of_kraus
    (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (Γ : ι → Matrix n n ℂ)
    (h : ∀ A, F A = entropyKrausChannel Γ A) : (entropyChoi F).PosSemidef := by
  have eq : entropyChoi F = ∑ a, gainChoiDensity (Γ a) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    change F (Matrix.single i j 1) x y = _
    rw [h, entropyKrausChannel, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => gainChoiDensity_entry _ _ _ _ _
  rw [eq, ← Matrix.nonneg_iff_posSemidef]
  exact Finset.sum_nonneg fun a _ => (gainChoiDensity_psd (Γ a)).nonneg

/-- The right drift coefficient in the physical, unweighted observable algebra. -/
def gaussianRegionalDrift {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • gaussianCoherent hQ p - (1/2 : ℂ) • gaussianRateOperator Q p

private theorem regGainDrift {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    gaussianHeisenberg hQ p A = gaussianObservableGain Q p A +
      (gaussianRegionalDrift hQ p)ᴴ * A + A * gaussianRegionalDrift hQ p := by
  let T := gaussianRateOperator Q p
  let H := gaussianCoherent hQ p
  have hT : Tᴴ = T := (gaussianRateOperator_isHermitian Q p).eq
  have hH : Hᴴ = H := (gaussianCoherent_isHermitian hQ p).eq
  have hj (a : ι) := integral_gaussian_dissipation_split hQ (p a) A
    (fun J => Jᴴ*A*J) (by fun_prop)
  unfold gaussianHeisenberg heisenbergJumpDissipator
  simp_rw [hj]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
      ← Matrix.sum_mul, ← Matrix.mul_sum]
  change Complex.I • (H*A-A*H) + (gaussianObservableGain Q p A - (1/2 : ℂ) • (T*A+A*T)) =
    _ + ((-Complex.I) • H - (1/2 : ℂ) • T)ᴴ * A + A * ((-Complex.I) • H - (1/2 : ℂ) • T)
  simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hT, hH, Matrix.mul_sub,
    Matrix.sub_mul, smul_sub, smul_add]
  abel


end PhysicalIntegral

open scoped Matrix.Norms.L2Operator

private abbrev regEnd (n : Type*) [Fintype n] :=
  Matrix n n ℂ →L[ℂ] Matrix n n ℂ

private def regConj (K : Matrix n n ℂ) : regEnd n :=
  (LinearMap.mulLeftRight ℂ (Kᴴ,K)).toContinuousLinearMap

private theorem regChoi_conj (K : Matrix n n ℂ) :
    (entropyChoi (regConj K).toLinearMap).PosSemidef := by
  apply regionalChoi_positive_of_kraus _ (fun _ : Unit => K)
  intro A
  simp [regConj, entropyKrausChannel]

private theorem regChoi_comp (F G : regEnd n)
    (hf : (entropyChoi F.toLinearMap).PosSemidef)
    (hg : (entropyChoi G.toLinearMap).PosSemidef) :
    (entropyChoi (F*G).toLinearMap).PosSemidef := by
  obtain ⟨Γ,hΓ⟩ := entropyChoi_posSemidef_yields_kraus _ hf
  obtain ⟨Ξ,hΞ⟩ := entropyChoi_posSemidef_yields_kraus _ hg
  apply regionalChoi_positive_of_kraus _ (fun i : (n × n) × (n × n) => Ξ i.2 * Γ i.1)
  intro A
  change F.toLinearMap (G.toLinearMap A) = _
  rw [hΓ, hΞ]
  simp [entropyKrausChannel, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul, mul_assoc,
    Matrix.conjTranspose_mul]

private theorem regChoi_pow (F : regEnd n) (hf : (entropyChoi F.toLinearMap).PosSemidef) (k : ℕ) :
    (entropyChoi (F^k).toLinearMap).PosSemidef := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply regionalChoi_positive_of_kraus _ (fun _ : Unit => (1 : Matrix n n ℂ))
    intro A
    simp [entropyKrausChannel]
  | succ k ih => rw [pow_succ]; exact regChoi_comp _ _ ih hf

open Filter
open scoped Topology

private theorem regChoi_limit (F : ℕ → regEnd n) (G : regEnd n)
    (h : Tendsto F atTop (𝓝 G)) (hp : ∀ k, (entropyChoi (F k).toLinearMap).PosSemidef) :
    (entropyChoi G.toLinearMap).PosSemidef := by
  have hc : Continuous fun T : regEnd n => entropyChoi T.toLinearMap := by
    apply continuous_matrix
    intro i j
    let ev := (Matrix.entryLinearMap ℂ ℂ i.2 j.2).toContinuousLinearMap
    change Continuous fun T : regEnd n => ev (T (Matrix.single i.1 j.1 1))
    exact ev.continuous.comp (ContinuousLinearMap.apply ℂ (Matrix n n ℂ) (Matrix.single i.1 j.1 (1 : ℂ))).continuous
  exact Matrix.posSemidef_is_closed.mem_of_tendsto ((hc.tendsto G).comp h) (Eventually.of_forall hp)

private theorem regChoi_sum_smul (F G : regEnd n) (s : ℝ) (hs : 0 ≤ s)
    (hf : (entropyChoi F.toLinearMap).PosSemidef) (hg : (entropyChoi G.toLinearMap).PosSemidef) :
    (entropyChoi (F+s•G).toLinearMap).PosSemidef := by
  have eq : entropyChoi (F+s•G).toLinearMap = entropyChoi F.toLinearMap + s • entropyChoi G.toLinearMap := by
    ext i j; rfl
  rw [eq]
  exact hf.add (hg.smul hs)

private theorem regStep_eq {Q : Matrix n n ℂ} [Nonempty n] (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) (s : ℝ) :
    let K := gaussianRegionalDrift hQ p
    let L := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
    let G := (gaussianRegionalGainMap hQ p).toContinuousLinearMap
    (1 : regEnd n) + s • L + s^2 • regConj K = regConj (1 + s • K) + s • G := by
  ext A : 1
  change A + s • (gaussianHeisenbergLinearMap hQ p A) +
    s^2 • ((gaussianRegionalDrift hQ p)ᴴ * A * gaussianRegionalDrift hQ p) =
    (1+s•gaussianRegionalDrift hQ p)ᴴ * A * (1+s•gaussianRegionalDrift hQ p) +
      s • gaussianObservableGain Q p A
  rw [gaussianHeisenbergLinearMap_apply hQ p hp, regGainDrift]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    star_trivial, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, smul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  abel

/-- The exact exponential of the original regional Gaussian observable
generator has positive Choi matrix at every nonnegative time. The proof takes
the norm limit of powers of completely positive, second-order corrected Euler steps. -/
theorem gaussianRegionalSemigroup_choi_posSemidef [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) :
    (entropyChoi (NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap)).toLinearMap).PosSemidef := by
  let L : regEnd n := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
  let K := gaussianRegionalDrift hQ p
  let F (s : ℝ) : regEnd n := 1 + (t*s) • L + (t*s)^2 • regConj K
  have hz (T : regEnd n) : (0 : ℝ) • T = 0 := by
    ext A : 1
    change (0 : ℝ) • T A = 0
    exact zero_smul ℝ _
  have hF0 : F 0 = 1 := by simp [F, hz]
  have hf : HasDerivAt F (t • L) 0 := by
    have d : HasDerivAt (fun s : ℝ => t*s) t 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul t
    simpa [F, hz, Pi.add_def] using (((d.smul_const L).const_add (1 : regEnd n)).add ((d.pow 2).smul_const (regConj K)))
  apply regChoi_limit _ _ (tendsto_chernoff_pow F (t•L) hF0 hf)
  intro k
  apply regChoi_pow
  change (entropyChoi ((1 : regEnd n) + _ • L + _ • regConj K).toLinearMap).PosSemidef
  rw [regStep_eq hQ p hp]
  apply regChoi_sum_smul _ _ _ (mul_nonneg ht (by positivity)) (regChoi_conj _)
  exact gaussianRegionalGain_choi_posSemidef hQ p


open scoped CStarAlgebra

/-- Any positive Choi matrix defines a completely positive map on all
finite matrix amplifications; this is the converse needed here. -/
def regionalCPOfChoi (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hf : (entropyChoi F).PosSemidef) :
    Matrix n n ℂ →CP Matrix n n ℂ where
  toLinearMap := F
  map_cstarMatrix_nonneg' k M hM := by
    obtain ⟨Γ,hΓ⟩ := entropyChoi_posSemidef_yields_kraus _ hf
    let D (j : n × n) : CStarMatrix (Fin k) (Fin k) (Matrix n n ℂ) :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ => Γ j)
    have hent (a : n × n) (i j : Fin k) : (star (D a) * M * D a) i j = (Γ a)ᴴ * M i j * Γ a := by
      change ((Matrix.diagonal (fun _ : Fin k => Γ a))ᴴ * CStarMatrix.ofMatrix.symm M *
        (Matrix.diagonal (fun _ : Fin k => Γ a))) i j = _
      rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rfl
    have he : M.map F = ∑ a, star (D a)*M*D a := by
      apply CStarMatrix.ext
      intro i j
      let e : CStarMatrix (Fin k) (Fin k) (Matrix n n ℂ) →+ Matrix n n ℂ :=
        { toFun := fun C => C i j
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change F (M i j) = e (∑ a, star (D a) * M * D a)
      rw [map_sum, hΓ]
      exact Finset.sum_congr rfl fun a _ => (hent a i j).symm
    rw [he]
    exact Finset.sum_nonneg fun a _ => star_left_conjugate_nonneg hM (D a)

/-- Bundled completely positive form of the actual regional observable semigroup. -/
def gaussianRegionalSemigroupCP [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) : Matrix n n ℂ →CP Matrix n n ℂ :=
  regionalCPOfChoi _ (gaussianRegionalSemigroup_choi_posSemidef hQ p hp t ht)

private theorem regExp_apply_fixed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (T : V →L[ℂ] V) (v : V) (hv : T v = 0) :
    NormedSpace.exp T v = v := by
  have hp (k : ℕ) : (T^(k+1)) v = 0 := by
    rw [pow_succ, mul_apply_eq_comp, hv, map_zero]
  let ev := ContinuousLinearMap.apply ℂ V v
  change ev (NormedSpace.exp T) = v
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) T,
    ev.map_tsum (NormedSpace.expSeries_summable' T), tsum_eq_single 0]
  · simp [ev]
  · intro k hk
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [ev, hp]

@[simp] theorem gaussianRegionalSemigroupCP_unital [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) : gaussianRegionalSemigroupCP hQ p hp t ht 1 = 1 := by
  apply regExp_apply_fixed
  change t • gaussianHeisenbergLinearMap hQ p 1 = 0
  rw [gaussianHeisenbergLinearMap_apply hQ p hp, show gaussianHeisenberg hQ p 1 = 0 by
    have e := gaussianHeisenberg_smul_one hQ p (1 : ℂ); rwa [one_smul] at e, smul_zero]


private def regKMSLeft [Nonempty n] (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (X : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℝ] ℂ where
  toFun := fun Y => kmsPairing Q hQ X Y
  map_add' := by intros; simp [kmsPairing, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  map_smul' := by intros; simp only [kmsPairing, RingHom.id_apply,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]

private def regKMSRight [Nonempty n] (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (Y : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℝ] ℂ where
  toFun := fun X => kmsPairing Q hQ X Y
  map_add' := by intros; simp [kmsPairing, Matrix.add_mul, Matrix.trace_add]
  map_smul' := by intros; simp only [kmsPairing, RingHom.id_apply,
    Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.trace_smul]

/-- KMS symmetry survives exponentiation, on the exact same physical semigroup. -/
theorem gaussianRegionalSemigroupCP_kms [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (X Y : Matrix n n ℂ) :
    kmsPairing Q hQ X (gaussianRegionalSemigroupCP hQ p hp t ht Y) =
      kmsPairing Q hQ (gaussianRegionalSemigroupCP hQ p hp t ht X) Y := by
  let T : regEnd n := t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
  have ht' (A B : Matrix n n ℂ) : kmsPairing Q hQ A (T B) = kmsPairing Q hQ (T A) B := by
    change regKMSLeft Q hQ A (t • gaussianHeisenbergLinearMap hQ p B) =
      regKMSRight Q hQ B (t • gaussianHeisenbergLinearMap hQ p A)
    rw [map_smul, map_smul]
    exact congrArg (fun z : ℂ => t • z) (by
      change kmsPairing Q hQ A (gaussianHeisenbergLinearMap hQ p B) =
        kmsPairing Q hQ (gaussianHeisenbergLinearMap hQ p A) B
      simp only [gaussianHeisenbergLinearMap_apply hQ p hp, gaussianHeisenberg_kms_symm hQ p hp])
  have hPow (k : ℕ) (A B : Matrix n n ℂ) :
      kmsPairing Q hQ A ((T^k) B) = kmsPairing Q hQ ((T^k) A) B := by
    induction k generalizing A B with
    | zero => simp
    | succ k ih =>
      calc
        _ = kmsPairing Q hQ A (T ((T^k) B)) := by rw [pow_succ']; rfl
        _ = kmsPairing Q hQ (T A) ((T^k) B) := ht' _ _
        _ = kmsPairing Q hQ ((T^k) (T A)) B := ih _ _
        _ = _ := by rw [pow_succ]; rfl
  let ev (A : Matrix n n ℂ) := (ContinuousLinearMap.apply ℂ (Matrix n n ℂ) A).restrictScalars ℝ
  let U := (regKMSLeft Q hQ X).toContinuousLinearMap.comp (ev Y)
  let V := (regKMSRight Q hQ Y).toContinuousLinearMap.comp (ev X)
  change U (NormedSpace.exp T) = V (NormedSpace.exp T)
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) T, U.map_tsum (NormedSpace.expSeries_summable' T),
    V.map_tsum (NormedSpace.expSeries_summable' T)]
  exact tsum_congr fun k => by
    simp only [map_smul]
    exact congrArg (fun z : ℂ => (k.factorial : ℝ)⁻¹ • z) (hPow k X Y)

/-- Appendix A weighted commutator column estimate for the literal finite
regional Gaussian semigroup: neither CP, normalization, detailed balance, nor
a Kraus decomposition appears as a premise. -/
theorem gaussianRegionalSemigroup_weighted_column_bound [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (Y : Matrix n n ℂ) :
    let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let R := entropyGibbsFourthUnit Q hQ
    (∑ i, entropyTransportHSquared (entropyWeightedComm R (entropyHermitianKrausList R Γ i) Y)) ≤
      4 * entropyTransportHSquared Y :=
  entropyCanonicalKraus_gibbs_weighted_column_bound Q hQ _
    (gaussianRegionalSemigroupCP_unital hQ p hp t ht) (gaussianRegionalSemigroupCP_kms hQ p hp t ht) Y


/-- The actual physical regional semigroup and its canonical Kraus list
satisfy the Gibbs-dressed commutator identity (7.1). -/
theorem gaussianRegionalSemigroup_commutator_eq_sum_pairs [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (m Y : Matrix n n ℂ) :
    let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let R := entropyGibbsFourthUnit Q hQ
    let H := entropyHermitianKrausList R Γ
    entropyKrausHSTransfer R Γ (entropyTransportMultiplier m Y) -
      entropyTransportMultiplier m (entropyKrausHSTransfer R Γ Y) =
        ∑ a, (H a * Y * entropyTransportPartner m (H a) -
          entropyTransportPartner m (H a) * Y * H a) := by
  let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
  have hr := (entropyCanonicalKraus_of_unital_cp Φ (gaussianRegionalSemigroupCP_unital hQ p hp t ht)).1
  apply entropyKrausHSTransfer_gibbs_commutator_eq_sum_pairs
  intro X Z
  rw [← hr Z, ← hr X]
  exact gaussianRegionalSemigroupCP_kms hQ p hp t ht X Z

/-- Restrict the Pauli proposals, not the Hamiltonian: the channel acts in the
full spin algebra and preserves the Gibbs state for the original system. -/
def tfimRegionalSemigroupCP (L : ℕ) (b : Boundary) (K g : ℝ) (B : Finset (Site L))
    (t : ℝ) (ht : 0 ≤ t) :
    Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ →CP
      Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  gaussianRegionalSemigroupCP (hamiltonian_isHermitian L b K g)
    (fun a : B × Fin 3 => pauliProposals L (a.1.1, a.2))
    (fun _ => pauliProposals_isHermitian L _) t ht

end TFIMCKG
