module
public import TFIMCKG.TFIMPartnerSourceCut
public import TFIMCKG.SpinBallGrowth
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Turning exponential approximability of the actual undressed observable
(Corollary 5.9) into exponential source tails, without a global Gibbs norm. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem entropyPartnerLeftSource_sub {Q : Matrix n n ℂ} (H : Q.IsHermitian) (U V : Matrix n n ℂ) :
    entropyPartnerLeftSource H (U-V) = entropyPartnerLeftSource H U - entropyPartnerLeftSource H V := by
  have hb : bohrMultiplier H gaussianParentBohrTimeMultiplier (U-V) =
      bohrMultiplier H gaussianParentBohrTimeMultiplier U - bohrMultiplier H gaussianParentBohrTimeMultiplier V := by
    let T : Matrix n n ℂ := H.eigenvectorUnitary
    let F (P : Matrix n n ℂ) := Matrix.of (fun i j => gaussianParentBohrTimeMultiplier
      (H.eigenvalues i-H.eigenvalues j) * (Tᴴ*P*T) i j)
    have hf : F (U-V) = F U - F V := by ext i j; simp [F,Matrix.sub_mul,mul_sub]
    change T * F (U-V) * Tᴴ = T * F U * Tᴴ - T * F V * Tᴴ
    rw [hf,Matrix.mul_sub,Matrix.sub_mul]
  simp only [entropyPartnerLeftSource,hb,entropyKrausConjugate,Matrix.mul_sub,Matrix.sub_mul]

private theorem norm_source_global {Q : Matrix n n ℂ} (H : Q.IsHermitian) (V : Matrix n n ℂ) :
    ‖entropyPartnerLeftSource H V‖ ≤ (1/2+‖Q‖/4)*‖V‖ := by
  have hb := (norm_sub_le (Q*V) (V*Q)).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  nlinarith [norm_entropyPartnerLeftSource H V]

/-- Real linearity in the source in particular implies continuity. The
dimension-dependent bound used here only takes a limit in one finite box; it
does not enter any of the uniform estimates. -/
theorem entropyPartnerLeftSource_lipschitz {Q : Matrix n n ℂ} (H : Q.IsHermitian) (U V : Matrix n n ℂ) :
    ‖entropyPartnerLeftSource H U-entropyPartnerLeftSource H V‖ ≤ (1/2+‖Q‖/4)*‖U-V‖ := by
  rw [← entropyPartnerLeftSource_sub]; exact norm_source_global _ _

private def shWeight (M : ℝ) (k : ℕ) : ℝ := 1/2+(5/4:ℝ)*(2*(k:ℝ)+3)^2*M

private theorem shWeight_nonneg {M : ℝ} (hM : 0≤M) (k : ℕ) : 0≤shWeight M k := by
  unfold shWeight; positivity

private theorem shWeight_summable (M c : ℝ) (hc : 0<c) :
    Summable fun k : ℕ => shWeight M k*Real.exp (-c*(k:ℝ)) := by
  let u := fun (p : ℕ) (k : ℕ) => (k:ℝ)^p*Real.exp (-c*(k:ℝ))
  have hh (p : ℕ) : Summable (u p) := Real.summable_pow_mul_exp_neg_nat_mul _ hc
  apply (((hh 0).mul_left (1/2+45/4*M)).add (((hh 1).mul_left (15*M)).add ((hh 2).mul_left (5*M)))).congr
  intro k
  simp only [u,shWeight]; ring

private theorem shBall_mono {L : ℕ} (b : Boundary) (x : Site L) {a c : ℕ} (h : a≤c) :
    spinLightConeBall b x a ⊆ spinLightConeBall b x c := fun _ hy =>
      (mem_spinLightConeBall_iff_dist b _ _ _).mpr (((mem_spinLightConeBall_iff_dist b _ _ _).mp hy).trans_le h)

private theorem shAlg_mono {s : Type*} [Fintype s] [DecidableEq s] {S T : Set s} (h : S⊆T) :
    spinCutAlgebra S ≤ spinCutAlgebra T := by
  apply Algebra.adjoin_mono
  rintro _ ⟨x,hx,hx'⟩; exact ⟨x,h hx,hx'⟩

private theorem shStep (L : ℕ) (b : Boundary) (K g : ℝ) (x : Site L) (k : ℕ)
    (U V : SpinCutMatrix (Site L))
    (hU : U∈spinCutAlgebra ((spinLightConeBall b x (k+1)) : Set _))
    (hV : V∈spinCutAlgebra ((spinLightConeBall b x k) : Set _)) :
    let H := hamiltonian_isHermitian L b K g
    ‖entropyPartnerLeftSource H U-entropyPartnerLeftSource H V‖ ≤ shWeight (max |K| |g|) k*‖U-V‖ := by
  intro H
  rw [← entropyPartnerLeftSource_sub]
  let B := spinLightConeBall b x (k+1)
  have hv : V∈spinCutAlgebra (B : Set _) := shAlg_mono (fun _ hy => shBall_mono b x (Nat.le_succ k) hy) hV
  have ho : U-V∈spinCutAlgebra (B : Set _) := (spinCutAlgebra (B : Set (Site L))).sub_mem hU hv
  apply (tfim_entropyPartnerLeftSource_local_norm L b K g B _ ho).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hb : (B.card:ℝ) ≤ (2*(k:ℝ)+3)^2 := by
    calc
      _ ≤ ((2*(k+1)+1:ℕ):ℝ)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x (k+1)
      _ = _ := by push_cast; ring
  unfold shWeight
  gcongr

/-- The full dressed source has exponentially small tail relative to dressing
the local approximant. Hypotheses are precisely exponential approximation of
the *undressed* matrix at every radius beyond ℓ, not localization of its
dressing or commutator. Constants are independent of box, center and ℓ. -/
theorem tfim_dressed_source_shell_tail (K g c : ℝ) (hc : 0<c) :
    ∃ C : ℝ, 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ : ℕ)
      (D : ℝ), 0≤D → ∀ (O : SpinCutMatrix (Site L)) (P : ℕ → SpinCutMatrix (Site L)),
      (∀ k, ℓ≤k → P k ∈ spinCutAlgebra ((spinLightConeBall b x k) : Set _)) →
      (∀ k, ℓ≤k → ‖O-P k‖ ≤ D*Real.exp (-c*(k:ℝ))) → ∀ N : ℕ, ℓ≤N →
    let H := hamiltonian_isHermitian L b K g
    ‖entropyPartnerLeftSource H O - entropyPartnerLeftSource H (P N)‖ ≤
      C*D*Real.exp (-(c/2)*(N:ℝ)) := by
  let M := max |K| |g|
  let a := c/2
  let w (k : ℕ) := shWeight M k*Real.exp (-a*(k:ℝ))
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  have ha : 0<a := half_pos hc
  have hw : Summable w := shWeight_summable M a ha
  have hw0 (k : ℕ) : 0 ≤ w k := mul_nonneg (shWeight_nonneg hM _) (Real.exp_pos _).le
  refine ⟨2*∑' k,w k,mul_nonneg (by norm_num) (tsum_nonneg hw0),?_⟩
  intro L b x ℓ D hD O P hP hd N hN H
  let m := entropyPartnerLeftSource H
  have hstep (k : ℕ) (hk : N≤k) :
      ‖m (P (k+1))-m (P k)‖ ≤ 2*D*Real.exp (-a*(N:ℝ))*w k := by
    have he : Real.exp (-c*((k+1:ℕ):ℝ)) ≤ Real.exp (-c*(k:ℝ)) := by
      apply Real.exp_le_exp.mpr; push_cast; linarith
    have hsub : ‖P (k+1)-P k‖ ≤ 2*D*Real.exp (-c*(k:ℝ)) := by
      have h1 := (norm_sub_le_norm_sub_add_norm_sub (P (k+1)) O (P k)).trans
        (add_le_add ((norm_sub_rev _ _).le.trans (hd _ (by omega))) (hd k (by omega)))
      nlinarith [h1,mul_le_mul_of_nonneg_left he hD]
    apply (shStep L b K g x k _ _ (hP _ (by omega)) (hP _ (by omega))).trans
    have hk' : (N:ℝ)≤(k:ℝ) := by exact_mod_cast hk
    have hex : Real.exp (-c*(k:ℝ)) ≤ Real.exp (-a*(N:ℝ))*Real.exp (-a*(k:ℝ)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      dsimp only [a]; nlinarith [mul_le_mul_of_nonneg_left hk' hc.le]
    apply (mul_le_mul_of_nonneg_left hsub (shWeight_nonneg hM k)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hex (by positivity : 0≤2*D)) (shWeight_nonneg hM k)).trans_eq
    dsimp only [w,M]; ring
  let u (q : ℕ) := m (P (N+q))-m (P N)
  have hfinite (q : ℕ) : ‖u q‖ ≤ (2*D*Real.exp (-a*(N:ℝ)))*(∑ k∈Finset.Ico N (N+q),w k) := by
    induction q with
    | zero => simp [u]
    | succ q ih =>
      have he : u (q+1)=(m (P ((N+q)+1))-m (P (N+q))) + u q := by
        dsimp [u]; rw [← Nat.add_assoc]; abel
      rw [he,← Nat.add_assoc,Finset.sum_Ico_succ_top (by omega : N≤N+q),mul_add]
      exact (norm_add_le _ _).trans ((add_le_add (hstep (N+q) (by omega)) ih).trans_eq (add_comm _ _))
  have hbound (q : ℕ) : ‖u q‖ ≤ (2*∑' k,w k)*D*Real.exp (-a*(N:ℝ)) := by
    apply (hfinite q).trans
    apply (mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ (fun k _ => hw0 k)) (by positivity : 0≤2*D*Real.exp (-a*(N:ℝ)))).trans_eq
    ring
  have hexp : Tendsto (fun q : ℕ => Real.exp (-c*((N+q:ℕ):ℝ))) atTop (𝓝 0) := by
    have hz : Tendsto (fun k : ℕ => Real.exp (-c*(k:ℝ))) atTop (𝓝 0) := by
      simpa using (Real.summable_pow_mul_exp_neg_nat_mul 0 hc).tendsto_atTop_zero
    exact hz.comp (tendsto_atTop_mono (fun q => Nat.le_add_left q N) tendsto_id)
  have hm0 : Tendsto (fun q : ℕ => ‖m (P (N+q))-m O‖) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x:=((1/2+‖hamiltonian L b K g‖/4)*D))).mul hexp
    rw [mul_zero] at ht
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro q
    apply (entropyPartnerLeftSource_lipschitz H _ _).trans
    rw [norm_sub_rev (P (N+q))]
    apply (mul_le_mul_of_nonneg_left (hd _ (by omega)) (by positivity : 0≤1/2+‖hamiltonian L b K g‖/4)).trans_eq
    ring
  have ht : Tendsto (fun q : ℕ => m (P (N+q))) atTop (𝓝 (m O)) := tendsto_iff_norm_sub_tendsto_zero.mpr hm0
  exact le_of_tendsto ((ht.sub (tendsto_const_nhds (x:=m (P N)))).norm) (Filter.Eventually.of_forall hbound)


set_option maxHeartbeats 1200000 in
/-- Actual locality of the dressed, not necessarily strictly local, source.
The two errors are the discarded undressed shells and real-time propagation
of the one retained local approximant. The near-scale norm is independently
controlled by the small amplitude of the original residual. -/
theorem tfim_dressed_source_local_approx (K g c : ℝ) (hc : 0<c) :
    ∃ C : ℝ, 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ : ℕ)
      (D : ℝ), 0≤D → ∀ (O : SpinCutMatrix (Site L)) (P : ℕ → SpinCutMatrix (Site L)),
      (∀ k, ℓ≤k → P k ∈ spinCutAlgebra ((spinLightConeBall b x k) : Set _)) →
      (∀ k, ℓ≤k → ‖O-P k‖ ≤ D*Real.exp (-c*(k:ℝ))) →
    let M := max |K| |g|
    let ν := 1+20*M*Real.exp 1
    let θ := Real.pi/(Real.pi+ν)
    let H := hamiltonian_isHermitian L b K g
    ‖entropyPartnerLeftSource H O‖ ≤
      (1/2+(5/4:ℝ)*(2*(ℓ:ℝ)+1)^2*M)*(‖O‖+D*Real.exp (-c*(ℓ:ℝ))) +
        C*D*Real.exp (-(c/2)*(ℓ:ℝ)) ∧
    ∀ (N r : ℕ), ℓ≤N → N+1≤r →
    ∃ V : SpinCutMatrix (Site L), V∈spinCutAlgebra ((spinLightConeBall b x r) : Set _) ∧
      ‖entropyPartnerLeftSource H O-V‖ ≤ C*D*Real.exp (-(c/2)*(N:ℝ)) +
        (sechExpMoment (θ*ν))^2*(2+10*(2*(N:ℝ)+3)^2*M)*
        (5*(2*(N:ℝ)+1)^2*M*(‖O‖+D*Real.exp (-c*(N:ℝ))))*
        Real.exp (-θ*((r:ℝ)-((N:ℝ)+2))) := by
  obtain ⟨C,hC,hh⟩ := tfim_dressed_source_shell_tail K g c hc
  refine ⟨C,hC,?_⟩
  intro L b x ℓ D hD O P hP hD' M ν θ H
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  let B := spinLightConeBall b x
  have hcard (n : ℕ) : ((B n).card:ℝ) ≤ (2*(n:ℝ)+1)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x n
  have hb (n : ℕ) (hn : ℓ≤n) : ‖P n‖ ≤ ‖O‖+D*Real.exp (-c*(n:ℝ)) := by
    have h1 := norm_le_norm_add_norm_sub' (P n) O
    rw [norm_sub_rev (P n) O] at h1
    linarith [hD' n hn]
  have htail := hh L b x ℓ D hD O P hP hD'
  constructor
  · have h1 := tfim_entropyPartnerLeftSource_local_norm L b K g (B ℓ) (P ℓ) (hP ℓ le_rfl)
    have h2 := htail ℓ le_rfl
    apply (norm_le_norm_add_norm_sub' (entropyPartnerLeftSource H O) (entropyPartnerLeftSource H (P ℓ))).trans
    apply add_le_add _ h2
    apply h1.trans
    gcongr
    · exact hcard ℓ
    · exact hb ℓ le_rfl
  · intro N r hN hNr
    let R := isHermitian_spinInteriorHamiltonian (bonds L b) (B r) K g
    have hp := hP N hN
    have hv : P N ∈ spinCutAlgebra ((B r) : Set _) :=
      shAlg_mono (fun _ hy => shBall_mono b x (by omega : N≤r) hy) hp
    refine ⟨entropyPartnerLeftSource R (P N),entropyPartnerLeftSource_mem_spinAlg _ R
      (spinInterior_mem _ _ _ _) hv,?_⟩
    apply (norm_sub_le_norm_sub_add_norm_sub _ (entropyPartnerLeftSource H (P N)) _).trans
    apply add_le_add (htail N hN)
    apply (tfim_entropyPartnerLeftSource_cut_exp L b K g x N r hNr (B N) (fun _ hy => hy) (P N) hp).trans
    have hcard' : ((B (N+1)).card:ℝ) ≤ (2*(N:ℝ)+3)^2 := (hcard (N+1)).trans_eq (by push_cast; ring)
    have hcon : (r:ℝ)-1-((N+1:ℕ):ℝ)=(r:ℝ)-((N:ℝ)+2) := by push_cast; ring
    rw [hcon]
    gcongr
    · exact hcard N
    · exact hb N hN

end TFIMCKG
