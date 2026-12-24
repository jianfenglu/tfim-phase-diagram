module
public import TFIMCKG.TFIMRegionalPartnerLocality
import all TFIMCKG.TFIMPartnerSourceShells
import all TFIMCKG.TFIMRegionalPartnerLocality

/-! Box-uniform dressed source for the physical C partner. The true residual remains amplitude-sensitive; no condition number or global Hamiltonian norm enters the estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra BigOperators Kronecker Topology

set_option maxHeartbeats 900000 in
theorem entropyFlow_uniform_dressed_source_cut_exp (M : ℝ) (hM : 0≤M) (K g : ℝ) (hKg : max |K| |g|≤M)
    (L : ℕ) (b : Boundary) (x : Site L)
    (ℓ r : ℕ) (hℓr : ℓ+1≤r) (W : Finset (Site L)) (hW : W ⊆ spinLightConeBall b x ℓ)
    (O : SpinCutMatrix (Site L)) (hO : O ∈ spinCutAlgebra (W : Set _)) :
    let ν := 1+20*M*Real.exp 1
    let θ := Real.pi/(Real.pi+ν)
    let T := spinLightConeBall b x (ℓ+1)
    let H := hamiltonian_isHermitian L b K g
    let R := isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
    ‖entropyPartnerLeftSource H O - entropyPartnerLeftSource R O‖ ≤
      (sechExpMoment (θ*ν))^2*(2+10*(T.card:ℝ)*M)*(5*(W.card:ℝ)*M*‖O‖)*
        Real.exp (-θ*((r:ℝ)-1-((ℓ+1:ℕ):ℝ))) := by
  intro ν θ T H R
  let Q := hamiltonian L b K g
  let Q' := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
  let A := Q*O-O*Q
  let D := (2+10*(T.card:ℝ)*M)*‖A‖
  have hD : 0≤D := by dsimp [D]; positivity
  have hν : 0≤ν := by dsimp [ν]; positivity
  have hden := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hθ : 0≤θ := (div_pos Real.pi_pos hden).le
  have hle : θ≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hv : θ*ν<2*Real.pi := by
    change Real.pi/(Real.pi+ν)*ν<_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
    nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le hν]
  obtain ⟨hA,hA'⟩ := tfim_commutator_supported_and_cut L b K g x ℓ r hℓr W hW O hO
  have ht (u : ℝ) : ‖heisenbergTime Q A u-heisenbergTime Q' (Q'*O-O*Q') u‖ ≤ D*min 1
      (Real.exp (-((r:ℝ)-1-((ℓ+1:ℕ):ℝ))+ν*|u|)) := by
    rw [show Q'*O-O*Q'=A from hA'.symm]
    apply (tfim_region_realTimeCut_ball L b K g x (ℓ+1) r hℓr T (fun _ h=>h) A hA u).trans
    let m := max |K| |g|
    let v := 1+20*m*Real.exp 1
    let z := -((r:ℝ)-1-((ℓ+1:ℕ):ℝ))
    change ((2+10*(T.card:ℝ)*m)*‖A‖)*min 1 (Real.exp (z+v*|u|))≤
      D*min 1 (Real.exp (z+ν*|u|))
    have h₁ : (2+10*(T.card:ℝ)*m)*‖A‖≤D := by
      unfold D
      gcongr
    have h₂ : v≤ν := by unfold v ν; gcongr
    have h₃ : Real.exp (z+v*|u|)≤Real.exp (z+ν*|u|) :=
      Real.exp_le_exp.mpr (add_le_add (le_refl z) (mul_le_mul_of_nonneg_right h₂ (abs_nonneg u)))
    exact mul_le_mul h₁ (min_le_min_left 1 h₃) (le_min zero_le_one (Real.exp_pos _).le) hD
  have hh := entropyPartnerLeftSource_cut H R O O hD hν hθ hle hv ht
  rw [sub_self,norm_zero,zero_add] at hh
  apply hh.trans
  have hb : ‖A‖ ≤ 10*(W.card:ℝ)*M*‖O‖ := by
    apply (tfim_local_commutator_norm L b K g W O hO).trans
    gcongr
  dsimp only [D]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (sq_nonneg _)) (Real.exp_pos _).le)
    (by norm_num : 0≤(2:ℝ))).trans_eq
  ring

set_option maxHeartbeats 900000 in
theorem entropyFlow_uniform_dressed_source_shell_tail (M c : ℝ) (hM : 0≤M) (hc : 0<c) :
    ∃ C : ℝ, 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ : ℕ)
      (D : ℝ), 0≤D → ∀ (O : SpinCutMatrix (Site L)) (P : ℕ → SpinCutMatrix (Site L)),
      (∀ k, ℓ≤k → P k ∈ spinCutAlgebra ((spinLightConeBall b x k) : Set _)) →
      (∀ k, ℓ≤k → ‖O-P k‖ ≤ D*Real.exp (-c*(k:ℝ))) → ∀ N : ℕ, ℓ≤N →
    let H := hamiltonian_isHermitian L b K g
    ‖entropyPartnerLeftSource H O - entropyPartnerLeftSource H (P N)‖ ≤
      C*D*Real.exp (-(c/2)*(N:ℝ)) := by
  let a := c/2
  let w (k : ℕ) := shWeight M k*Real.exp (-a*(k:ℝ))
  have ha : 0<a := half_pos hc
  have hw : Summable w := shWeight_summable M a ha
  have hw0 (k : ℕ) : 0 ≤ w k := mul_nonneg (shWeight_nonneg hM _) (Real.exp_pos _).le
  refine ⟨2*∑' k,w k,mul_nonneg (by norm_num) (tsum_nonneg hw0),?_⟩
  intro K g hKg L b x ℓ D hD O P hP hd N hN H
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
    have hMono : shWeight (max |K| |g|) k≤shWeight M k := by unfold shWeight; gcongr
    apply (mul_le_mul_of_nonneg_right hMono (norm_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left hsub (shWeight_nonneg hM k)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hex (by positivity : 0≤2*D)) (shWeight_nonneg hM k)).trans_eq
    dsimp only [w]; ring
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

set_option maxHeartbeats 900000 in
theorem entropyFlow_uniform_dressed_source_local_approx (M c : ℝ) (hM : 0≤M) (hc : 0<c) :
    ∃ C : ℝ, 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ : ℕ)
      (D : ℝ), 0≤D → ∀ (O : SpinCutMatrix (Site L)) (P : ℕ → SpinCutMatrix (Site L)),
      (∀ k, ℓ≤k → P k ∈ spinCutAlgebra ((spinLightConeBall b x k) : Set _)) →
      (∀ k, ℓ≤k → ‖O-P k‖ ≤ D*Real.exp (-c*(k:ℝ))) →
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
  obtain ⟨C,hC,hh⟩ := entropyFlow_uniform_dressed_source_shell_tail M c hM hc
  refine ⟨C,hC,?_⟩
  intro K g hKg L b x ℓ D hD O P hP hD' ν θ H
  let B := spinLightConeBall b x
  have hcard (n : ℕ) : ((B n).card:ℝ) ≤ (2*(n:ℝ)+1)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x n
  have hb (n : ℕ) (hn : ℓ≤n) : ‖P n‖ ≤ ‖O‖+D*Real.exp (-c*(n:ℝ)) := by
    have h1 := norm_le_norm_add_norm_sub' (P n) O
    rw [norm_sub_rev (P n) O] at h1
    linarith [hD' n hn]
  have htail := hh K g hKg L b x ℓ D hD O P hP hD'
  constructor
  · have h1 := tfim_entropyPartnerLeftSource_local_norm L b K g (B ℓ) (P ℓ) (hP ℓ le_rfl)
    have h2 := htail ℓ le_rfl
    apply (norm_le_norm_add_norm_sub' (entropyPartnerLeftSource H O) (entropyPartnerLeftSource H (P ℓ))).trans
    apply add_le_add _ h2
    apply h1.trans
    have hm : 0≤max |K| |g| := (abs_nonneg K).trans (le_max_left _ _)
    have hCardM : ((B ℓ).card:ℝ)*(max |K| |g|)≤(2*(ℓ:ℝ)+1)^2*M :=
      mul_le_mul (hcard ℓ) hKg hm (sq_nonneg _)
    have hU : (1/2+(5/4:ℝ)*((B ℓ).card:ℝ)*(max |K| |g|))≤
        1/2+(5/4:ℝ)*(2*(ℓ:ℝ)+1)^2*M := by
      nlinarith only [mul_le_mul_of_nonneg_left hCardM (by norm_num : 0≤(5/4:ℝ))]
    exact mul_le_mul hU (hb ℓ le_rfl) (norm_nonneg _) (by positivity)
  · intro N r hN hNr
    let R := isHermitian_spinInteriorHamiltonian (bonds L b) (B r) K g
    have hp := hP N hN
    have hv : P N ∈ spinCutAlgebra ((B r) : Set _) :=
      shAlg_mono (fun _ hy => shBall_mono b x (by omega : N≤r) hy) hp
    refine ⟨entropyPartnerLeftSource R (P N),entropyPartnerLeftSource_mem_spinAlg _ R
      (spinInterior_mem _ _ _ _) hv,?_⟩
    apply (norm_sub_le_norm_sub_add_norm_sub _ (entropyPartnerLeftSource H (P N)) _).trans
    apply add_le_add (htail N hN)
    apply (entropyFlow_uniform_dressed_source_cut_exp M hM K g hKg L b x N r hNr (B N) (fun _ hy => hy) (P N) hp).trans
    have hcard' : ((B (N+1)).card:ℝ) ≤ (2*(N:ℝ)+3)^2 := (hcard (N+1)).trans_eq (by push_cast; ring)
    have hcon : (r:ℝ)-1-((N+1:ℕ):ℝ)=(r:ℝ)-((N:ℝ)+2) := by push_cast; ring
    rw [hcon]
    gcongr
    · exact hcard N
    · exact hb N hN

set_option maxHeartbeats 900000 in
theorem entropyFlow_uniform_dressed_source_exp_localization (M c : ℝ) (hM : 0≤M) (hc : 0<c) :
    ∃ a A C : ℝ, 0<a ∧ 0≤A ∧ 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (x : Site L) (ℓ : ℕ)
      (D : ℝ), 0≤D → ∀ (O : SpinCutMatrix (Site L)) (P : ℕ → SpinCutMatrix (Site L)),
      (∀ k, ℓ≤k → P k∈spinCutAlgebra ((spinLightConeBall b x k) : Set _)) →
      (∀ k, ℓ≤k → ‖O-P k‖ ≤ D*Real.exp (-c*(k:ℝ))) →
    let H := hamiltonian_isHermitian L b K g
    ‖entropyPartnerLeftSource H O‖ ≤
      (1/2+(5/4:ℝ)*(2*(ℓ:ℝ)+1)^2*M)*(‖O‖+D*Real.exp (-c*(ℓ:ℝ))) +
        A*D*Real.exp (-(c/2)*(ℓ:ℝ)) ∧
    ∀ (N : ℕ), ℓ≤N → ∃ V : SpinCutMatrix (Site L),
      V∈spinCutAlgebra ((spinLightConeBall b x (2*N+4)) : Set _) ∧
      ‖entropyPartnerLeftSource H O-V‖ ≤ C*(D+‖O‖)*Real.exp (-a*(N:ℝ)) := by
  obtain ⟨A,hA,hsrc⟩ := entropyFlow_uniform_dressed_source_local_approx M c hM hc
  let ν := 1+20*M*Real.exp 1
  let θ := Real.pi/(Real.pi+ν)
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
  intro K g hKg L b x ℓ D hD O P hp herr H
  obtain ⟨hbound,hloc⟩ := hsrc K g hKg L b x ℓ D hD O P hp herr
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

end TFIMCKG
