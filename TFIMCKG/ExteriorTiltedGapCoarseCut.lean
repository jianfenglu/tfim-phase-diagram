module
public import TFIMCKG.ExteriorTiltedWeylTensor
public import TFIMCKG.ExteriorUniformCollarClock

/-! Original Gaussian heat, reverse cubic-unitary transport, and the
correct quartic initial cutoff. The old R² overlap threshold is never
used. Beyond the coarse radius the cutoff error is uniformly quadratic
in graph-volume at most, which is paid with tenth-power conversion. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
variable {L : ℕ}

def exteriorTiltGapCoarseRadius (k c : ℝ) (R : ℕ) : ℕ :=
  max 8 ⌈(64*(k+1)/c)⌉₊*(R+1)^4

private theorem tilt_gap_cut_scale (k c : ℝ) (hk : 0≤k) (hc : 0<c)
    (R l : ℕ) (hl : exteriorTiltGapCoarseRadius k c R≤l) :
    8*(R+1)≤l ∧ 8*(k+1)*(1+(R:ℝ))^4≤(c/8)*(l:ℝ) := by
  let D := max 8 ⌈(64*(k+1)/c)⌉₊
  have hD : 8≤D := le_max_left ..
  have hpow : R+1≤(R+1)^4 := by
    simpa using Nat.pow_le_pow_right (by omega : 0<R+1) (show 1≤4 by norm_num)
  have hG : 8*(R+1)≤l :=
    (Nat.mul_le_mul hD hpow).trans hl
  have hdc : (64*(k+1)/c)≤(D:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 8 ⌈(64*(k+1)/c)⌉₊)
  have hdl : (D:ℝ)*(1+(R:ℝ))^4≤(l:ℝ) := by
    have h₀ : D*(R+1)^4≤l := hl
    exact_mod_cast (show D*(1+R)^4≤l by simpa [Nat.add_comm] using h₀)
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hdc)
    (pow_nonneg (show 0≤1+(R:ℝ) by positivity) 4)
  refine ⟨hG,?_⟩
  nlinarith only [hh,mul_le_mul_of_nonneg_left hdl hc.le]

set_option maxHeartbeats 2000000 in
theorem exterior_tilted_gap_coarse_cut (M k CL α : ℝ)
    (hM : 0≤M) (hk : 0≤k) (hCL : 0≤CL) (hα : 0<α) :
    ∃ Q c : ℝ,0≤Q ∧ 0<c ∧
    ∀ (L : ℕ) (b : Boundary) (K g : ℝ),max |K| |g|≤M →
    ∀ (i : Site L) (R l : ℕ),exteriorTiltGapCoarseRadius k c R≤l →
    ∀ (U : ℝ→ExteriorLROp (Site L)) (u : ℝ),u∈Icc (0:ℝ) 1 →
      star (U u)*U u=1 → exteriorLRBothOrientations L b U CL α →
    let n := exteriorTiltVacuumComplement i
    let hH := hamiltonian_isHermitian L b K g
    let P := exteriorDoubledHeatEuclidean hH (exteriorTFIMRegionalProposal L (spinLightConeBall b i R))
      (exteriorTiltAbsorptionClock k R)
    let A := n*(star (U u)*P*U u)
    ∃ A₀,exteriorDoubledLocalCLM (spinLightConeBall b i l:Set (Site L)) A₀ ∧
      ‖A-A₀‖≤Q/(1+(l:ℝ))^8 := by
  obtain ⟨H,c,hH,hc,hCut⟩ := exterior_tfim_uniform_ball_heat_cut_error M hM
  let β := α/Real.sqrt (Real.sqrt 4)
  have hβ : 0<β := by unfold β; positivity
  obtain ⟨Z₁,hZ₁,hP₁⟩ := transport_stretched_to_power (c/8) (1/4) (by positivity) (by norm_num) 10
  obtain ⟨Z₂,hZ₂,hP₂⟩ := transport_stretched_to_power β (1/4) hβ (by norm_num) 10
  refine ⟨4*(H*Z₁+CL*Z₂),c,by positivity,hc,?_⟩
  intro L b K g hKg i R l hl U u hu hUU hLR n hH₀ P A
  obtain ⟨hLR₀,hRate⟩ := tilt_gap_cut_scale k c hk hc R l hl
  let s := l/2
  let r := l-s
  let X := spinLightConeBall b i s
  let B := spinLightConeBall b i R
  let t := exteriorTiltAbsorptionClock k R
  let hQ := isHermitian_spinInteriorHamiltonian (bonds L b) X K g
  let p := exteriorTFIMRegionalProposal L B
  let P₀ := exteriorDoubledHeatEuclidean hQ p t
  have hs : R+1<s := by unfold s; omega
  have hr : 0<r := by unfold r s; omega
  have hBS : B⊆X := by
    intro x hx
    exact (mem_spinLightConeBall_iff_dist b i x s).mpr
      (((mem_spinLightConeBall_iff_dist b i x R).mp hx).trans_le (by omega))
  have hLoc := exterior_tfim_common_cut_heat_local L b K g B X hBS t
  have hp (j : B×Fin 3) : (p j).IsHermitian := pauliProposals_isHermitian L _
  have hn (j : B×Fin 3) : ‖p j‖≤1 := norm_pauliProposals_spectral_le ..
  have hP₀ : ‖P₀‖≤1 := by
    unfold P₀
    rw [exterior_doubled_heat_eq_generator_exp]
    exact exterior_doubled_generator_semigroup_contraction hQ p hp hn t (Real.exp_pos _).le
  let Y := exteriorLRSpinNeighborhood b X r
  let T := exteriorLRPairedTwirl Y (star (U u)*P₀*U u)
  have hLoc' :
      exteriorDoubledLocalCLM (Y:Set (Site L)) T ∧
      ‖star (U u)*P₀*U u-T‖≤CL*(X.card:ℝ)*‖P₀‖*Real.exp (-α*Real.sqrt (Real.sqrt (r:ℝ))) := by
    simpa only [Bool.false_eq_true,ite_false,Y,T] using hLR X r hr P₀ hLoc u hu false
  have hY : (Y:Set (Site L))⊆spinLightConeBall b i l := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
    have hix := (mem_spinLightConeBall_iff_dist b i x s).mp hx
    have hxy := (mem_spinLightConeBall_iff_dist b x y r).mp hy
    have ht := (tfimCutGraph_reachable b i x).dist_triangle_left y
    apply (mem_spinLightConeBall_iff_dist b i y l).mpr
    unfold r at hxy
    omega
  have h1 : ({i}:Set (Site L))⊆spinLightConeBall b i l := by
    intro x hx
    have h := Set.mem_singleton_iff.mp hx
    subst x
    exact Finset.mem_coe.mpr (mem_spinLightConeBall_center b i (by omega))
  refine ⟨n*T,exterior_doubled_local_clm_mul
    (exterior_lr_doubled_support_mono h1 (exterior_tilt_vacuum_complement_local i))
    (exterior_lr_doubled_support_mono hY hLoc'.1),?_⟩
  have hU : ‖U u‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [exterior_tilt_norm_of_unitary_apply (U u) v hUU,one_mul]
  have hUs : ‖star (U u)‖≤1 := (norm_star (U u)).trans_le hU
  have hConj (Z : ExteriorLROp (Site L)) : ‖star (U u)*Z*U u‖≤‖Z‖ :=
    (norm_mul_le ..).trans <| (mul_le_of_le_one_right (norm_nonneg _) hU).trans <|
      (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) hUs)
  have hd : ‖P-P₀‖≤t*(B.card:ℝ)*H*Real.exp (-c*((s:ℝ)-(R:ℝ)-1)) :=
    hCut K g hKg L b i R s hs t (Real.exp_pos _).le
  have he : (l:ℝ)/4≤(s:ℝ)-(R:ℝ)-1 := by
    have hn : l+4*(R+1)≤4*s := by unfold s; omega
    have hn' : (l:ℝ)+4*((R:ℝ)+1)≤4*(s:ℝ) := by exact_mod_cast hn
    linarith only [hn']
  have hRoot : Real.sqrt (Real.sqrt (l:ℝ))≤(l:ℝ) := by
    have hl₁ : 1≤(l:ℝ) := by exact_mod_cast (show 1≤l by omega)
    have hq : (l:ℝ)≤(l:ℝ)^2 := by
      nlinarith only [mul_nonneg (show 0≤(l:ℝ)-1 by linarith only [hl₁]) (Nat.cast_nonneg (α:=ℝ) l)]
    have hh : Real.sqrt (l:ℝ)≤(l:ℝ) := (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _,hq⟩
    exact (Real.sqrt_le_sqrt hh).trans hh
  have hRootEq : Real.sqrt (Real.sqrt (l:ℝ))=(l:ℝ)^(1/4:ℝ) := by
    simp only [Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg (α:=ℝ) l)]
    norm_num
  have hdc : ‖P-P₀‖≤(B.card:ℝ)*H*Real.exp (-(c/8)*(l:ℝ)^(1/4:ℝ)) := by
    apply hd.trans
    unfold t exteriorTiltAbsorptionClock
    calc
      _ = (B.card:ℝ)*H*Real.exp (8*(k+1)*(1+(R:ℝ))^4-c*((s:ℝ)-(R:ℝ)-1)) := by
        rw [Real.exp_sub]
        simp only [Real.exp_neg,div_eq_mul_inv,neg_mul]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        rw [←hRootEq]
        nlinarith only [hRate,mul_le_mul_of_nonneg_left he hc.le,
          mul_le_mul_of_nonneg_left hRoot (show 0≤c/8 by positivity)]
  have hRc : (l:ℝ)/4≤(r:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    exact_mod_cast (show l≤r*4 by unfold r s; omega)
  have hrRoot := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hRc)
  rw [Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_div (Real.sqrt_nonneg _)] at hrRoot
  have hExp : Real.exp (-α*Real.sqrt (Real.sqrt (r:ℝ)))≤Real.exp (-β*(l:ℝ)^(1/4:ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [←hRootEq]
    have h := mul_le_mul_of_nonneg_left hrRoot hα.le
    unfold β
    linarith only [h,show -(α/Real.sqrt (Real.sqrt 4))*Real.sqrt (Real.sqrt (l:ℝ))=
      -(α*(Real.sqrt (Real.sqrt (l:ℝ))/Real.sqrt (Real.sqrt 4))) by ring]
  have hLc :
      ‖star (U u)*P₀*U u-T‖≤CL*(X.card:ℝ)*Real.exp (-β*(l:ℝ)^(1/4:ℝ)) := by
    apply hLoc'.2.trans
    exact mul_le_mul (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hP₀ (show 0≤CL*(X.card:ℝ) by positivity))
      hExp (Real.exp_pos _).le (by positivity)
  have hA : ‖A-n*T‖≤‖P-P₀‖+‖star (U u)*P₀*U u-T‖ := by
    have he : A-n*T=n*((star (U u)*(P-P₀)*U u)+(star (U u)*P₀*U u-T)) := by
      dsimp [A]
      simp only [mul_add,mul_sub,sub_mul]
      abel
    rw [he]
    apply (norm_mul_le ..).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (exterior_tilt_vacuum_complement_norm i)).trans
    exact (norm_add_le ..).trans (add_le_add (hConj (P-P₀)) le_rfl)
  have hcard (q : ℕ) (hq : q≤l) : ((spinLightConeBall b i q).card:ℝ)≤4*(1+(l:ℝ))^2 := by
    have hq' : (q:ℝ)≤l := by exact_mod_cast hq
    have h := card_spinLightConeBall_le_square b i q
    have h' : ((spinLightConeBall b i q).card:ℝ)≤(2*(q:ℝ)+1)^2 := by exact_mod_cast h
    have hb : 2*(q:ℝ)+1≤2*(1+(l:ℝ)) := by linarith only [hq']
    exact h'.trans ((pow_le_pow_left₀ (by positivity) hb 2).trans_eq (by ring))
  have hC₁ := hcard R (by omega)
  have hC₂ := hcard s (by unfold s; omega)
  apply hA.trans
  calc
    _ ≤ (B.card:ℝ)*H*Real.exp (-(c/8)*(l:ℝ)^(1/4:ℝ))+
        CL*(X.card:ℝ)*Real.exp (-β*(l:ℝ)^(1/4:ℝ)) := add_le_add hdc hLc
    _ ≤ (4*(1+(l:ℝ))^2)*H*(Z₁/(1+(l:ℝ))^10)+
        CL*(4*(1+(l:ℝ))^2)*(Z₂/(1+(l:ℝ))^10) := by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_right hC₁ hH) (hP₁ l)
          (Real.exp_pos _).le (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hC₂ hCL) (hP₂ l)
          (Real.exp_pos _).le (by positivity)
    _ = _ := by field_simp <;> ring

end TFIMCKG
