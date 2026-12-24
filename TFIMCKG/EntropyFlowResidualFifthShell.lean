module
public import TFIMCKG.EntropyFlowResidualPhysicalCut
public import TFIMCKG.ExteriorTransportLocalTail

/-! The fifth-power scale of the physical V residuals, with their *previous*
scale norm decay. The fourth-power collar thus produces a twentieth-root
tail; using the dyadic 1/4 estimate of the different U flow is not valid. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

theorem entropyFlow_expansionScale_add_lower (r₀ : ℕ) (hr : 2≤r₀) (j k : ℕ) :
    regionalExpansionScale r₀ j+k≤regionalExpansionScale r₀ (j+k) := by
  have h := regionalExpansionScale_strictMono r₀ hr
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := h (Nat.lt_succ_self (j+k))
    change (regionalExpansionScale r₀ j+k).succ≤regionalExpansionScale r₀ (j+k).succ
    exact (Nat.succ_le_succ ih).trans hs

theorem entropyFlow_fifth_exponential_tail (r₀ : ℕ) (hr : 2≤r₀) (j : ℕ)
    (c : ℝ) (hc : 0<c) :
    (∑' n : ℕ, Real.exp (-c*(regionalExpansionScale r₀ (j+n):ℝ))) ≤
      Real.exp (-c*(regionalExpansionScale r₀ j:ℝ))/(1-Real.exp (-c)) := by
  let q := Real.exp (-c)
  let a := Real.exp (-c*(regionalExpansionScale r₀ j:ℝ))
  let u (n : ℕ) := Real.exp (-c*(regionalExpansionScale r₀ (j+n):ℝ))
  have hq : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hG : Summable (fun n : ℕ => q^n) := summable_geometric_of_lt_one (Real.exp_pos _).le hq
  have hu (n : ℕ) : u n≤a*q^n := by
    unfold u a q
    rw [←Real.exp_nat_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hle : (regionalExpansionScale r₀ j:ℝ)+(n:ℝ)≤
        (regionalExpansionScale r₀ (j+n):ℝ) := by exact_mod_cast entropyFlow_expansionScale_add_lower r₀ hr j n
    calc
      _ ≤ (-c)*((regionalExpansionScale r₀ j:ℝ)+(n:ℝ)) :=
        mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr hc.le)
      _ = _ := by ring
  have hA := hG.mul_left a
  have hU : Summable u := hA.of_nonneg_of_le (fun _=>(Real.exp_pos _).le) hu
  apply (hU.tsum_le_tsum hu hA).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one (Real.exp_pos _).le hq,div_eq_mul_inv]

theorem entropyFlow_quartic_fifth_prefix (r₀ : ℕ) (hr : 2≤r₀) (D : ℝ) (hD : 1≤D) (ℓ : ℕ)
    (hStart : D*(1+(r₀:ℝ))^4≤(ℓ:ℝ)) :
    ∃ N : ℕ, 0<N ∧ N≤ℓ+1 ∧
      (∀ j<N, D*(1+(regionalExpansionScale r₀ j:ℝ))^4≤(ℓ:ℝ)) ∧
      ((ℓ:ℝ)/D)^(1/20:ℝ) < 1+(regionalExpansionScale r₀ (N-1):ℝ) := by
  classical
  have hDp : 0<D := zero_lt_one.trans_le hD
  let F (j : ℕ) := (ℓ:ℝ)<D*(1+(regionalExpansionScale r₀ j:ℝ))^4
  have hex : F (ℓ+1) := by
    let y := (regionalExpansionScale r₀ (ℓ+1):ℝ)
    have hy : (ℓ:ℝ)+1≤y := by
      have h := regionalExpansionScale_lower r₀ hr (ℓ+1)
      have hz : ((ℓ+1:ℕ):ℝ)≤(regionalExpansionScale r₀ (ℓ+1):ℝ) := by exact_mod_cast (show ℓ+1≤regionalExpansionScale r₀ (ℓ+1) by omega)
      simpa [y,Nat.cast_add] using hz
    have h1y : 1≤1+y := le_add_of_nonneg_right (by dsimp only [y]; positivity)
    change (ℓ:ℝ)<D*(1+y)^4
    calc
      _ < 1+y := by linarith
      _ ≤ (1+y)^4 := le_self_pow₀ h1y (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hD
  let hSome : ∃j,F j := ⟨ℓ+1,hex⟩
  let N := Nat.find hSome
  have hN := Nat.find_spec hSome
  have hNz : 0<N := by
    by_contra h
    have he : N=0 := by omega
    change (ℓ:ℝ)<D*(1+(regionalExpansionScale r₀ N:ℝ))^4 at hN
    rw [he] at hN
    exact (not_lt_of_ge hStart) hN
  refine ⟨N,hNz,Nat.find_min' hSome hex,fun j hj=>le_of_not_gt (Nat.find_min hSome hj),?_⟩
  let y : ℝ := regionalExpansionScale r₀ (N-1)
  have hy : 0≤y := by dsimp only [y]; positivity
  have hEq : (regionalExpansionScale r₀ N:ℝ)=y^5 := by
    have he : N=N-1+1 := by omega
    conv_lhs => rw [he]
    simp only [regionalExpansionScale,Nat.cast_pow,y]
  have hpow : 1+y^5≤(1+y)^5 := by
    nlinarith only [mul_nonneg (show 0≤(5:ℝ) by norm_num) hy,
      mul_nonneg (show 0≤(10:ℝ) by norm_num) (pow_nonneg hy 2),
      mul_nonneg (show 0≤(10:ℝ) by norm_num) (pow_nonneg hy 3),
      mul_nonneg (show 0≤(5:ℝ) by norm_num) (pow_nonneg hy 4)]
  have hs : (ℓ:ℝ)/D < (1+y)^20 := by
    have hp := pow_le_pow_left₀ (show 0≤1+y^5 by positivity) hpow 4
    have hN' : (ℓ:ℝ)/D<(1+y^5)^4 := by
      apply (div_lt_iff₀ hDp).mpr
      change (ℓ:ℝ)<D*(1+(regionalExpansionScale r₀ N:ℝ))^4 at hN
      simpa only [hEq,mul_comm] using hN
    exact hN'.trans_le (by simpa only [←pow_mul] using hp)
  have hroot := Real.rpow_lt_rpow (by positivity : 0≤(ℓ:ℝ)/D) hs
    (by norm_num : (0:ℝ)<1/20)
  have hrpow : ((1+y)^20)^(1/20:ℝ)=1+y := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤1+y)]
    norm_num
  rw [hrpow] at hroot
  exact hroot

theorem entropyFlow_residual_majorant_summable {E : Type*}
    [NormedAddCommGroup E] (r₀ : ℕ) (hr : 2≤r₀) (C c : ℝ) (_hC : 0≤C) (hc : 0<c)
    (T : ℕ→E) (hT : ∀j, ‖T (j+1)‖≤C*Real.exp (-c*(regionalExpansionScale r₀ j:ℝ))) :
    Summable (fun j=>‖T j‖) := by
  apply (summable_nat_add_iff 1).mp
  have hG : Summable (fun j : ℕ=>Real.exp (-c*(regionalExpansionScale r₀ j:ℝ))) :=
    Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc)
      (fun j=>by
        have h := regionalExpansionScale_lower r₀ hr j
        exact_mod_cast (show j≤regionalExpansionScale r₀ j by omega))
  exact (hG.mul_left C).of_nonneg_of_le (fun _=>norm_nonneg _) hT

/-- All summands above the supported prefix decay at the preceding physical
scale. The exponential is in ℓ^(1/20), independently of volume. -/
theorem entropyFlow_residual_fifth_shell {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set ι) (r₀ : ℕ) (hr : 2≤r₀) (D : ℝ) (hD : 1≤D) (ℓ : ℕ)
    (hStart : D*(1+(r₀:ℝ))^4≤(ℓ:ℝ))
    (T U : ℕ→(ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι))
    (C c δ : ℝ) (hC : 0≤C) (hc : 0<c) (hδ : 0≤δ)
    (hT : ∀j, ‖T (j+1)‖≤C*Real.exp (-c*(regionalExpansionScale r₀ j:ℝ)))
    (hU : ∀j,D*(1+(regionalExpansionScale r₀ j:ℝ))^4≤(ℓ:ℝ) →
      exteriorDoubledLocalCLM S (U j) ∧ ‖T j-U j‖≤δ) :
    ∃ V : ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι,
      exteriorDoubledLocalCLM S V ∧
      ‖(∑' j,T j)-V‖≤((ℓ:ℝ)+1)*δ+
        C*Real.exp c*Real.exp (-c*(((ℓ:ℝ)/D)^(1/20:ℝ)))/(1-Real.exp (-c)) := by
  obtain ⟨N,hNp,hN,hpre,hroot⟩ := entropyFlow_quartic_fifth_prefix r₀ hr D hD ℓ hStart
  have hsum := entropyFlow_residual_majorant_summable r₀ hr C c hC hc T hT
  obtain ⟨hLocal,hErr⟩ := exterior_local_supported_series_prefix N T U hsum
    (fun j hj=>(hU j (hpre j hj)).1)
  refine ⟨_,hLocal,hErr.trans (add_le_add ?_ ?_)⟩
  · have h : (∑ j∈Finset.range N,‖T j-U j‖)≤(N:ℝ)*δ := by
      apply (Finset.sum_le_sum (fun j hj=>(hU j (hpre j (Finset.mem_range.mp hj))).2)).trans_eq
      simp [nsmul_eq_mul]
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hδ)
  · have hShift : Summable (fun j=>‖T (j+N)‖) := (summable_nat_add_iff N).mpr hsum
    have hG : Summable (fun j : ℕ=>Real.exp (-c*(regionalExpansionScale r₀ j:ℝ))) :=
      Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc)
        (fun j=>by
          have h := regionalExpansionScale_lower r₀ hr j
          exact_mod_cast (show j≤regionalExpansionScale r₀ j by omega))
    have hGS := (summable_nat_add_iff (N-1)).mpr hG
    have hcomp (k : ℕ) : ‖T (k+N)‖≤C*Real.exp (-c*(regionalExpansionScale r₀ (k+(N-1)):ℝ)) := by
      have he : k+(N-1)+1=k+N := by omega
      rw [←he]
      exact hT (k+(N-1))
    apply (hShift.tsum_le_tsum hcomp (hGS.mul_left C)).trans
    rw [tsum_mul_left]
    have hTail := entropyFlow_fifth_exponential_tail r₀ hr (N-1) c hc
    simp only [Nat.add_comm (N-1)] at hTail
    apply (mul_le_mul_of_nonneg_left hTail hC).trans
    have hDen : 0≤1-Real.exp (-c) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hDen
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hroot.le)]

end TFIMCKG
