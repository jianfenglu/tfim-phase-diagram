module
public import TFIMCKG.ExteriorTiltLRComm
public import TFIMCKG.ExteriorTransportLocalTail

/-! The low/high dyadic diffusion mechanism in A (6.6), keeping all
operators on the physical doubled space. In particular the low part
uses stationarity for the tilted heat filter, not for the untilted
one. The high part only pays the decaying iterates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exterior_tilted_filter_split
    (D P P₀ : ExteriorLROp ι) (Ω : ExteriorSpinHilbert ι)
    (hP : P₀ Ω=Ω) :
    (1-P) (D Ω)=(P₀-P) (D Ω)-(exteriorTiltCLMComm P₀ D) Ω := by
  change D Ω-P (D Ω)=(P₀ (D Ω)-P (D Ω))-(P₀ (D Ω)-D (P₀ Ω))
  rw [hP]
  abel

set_option maxHeartbeats 1200000 in
theorem exterior_tilted_diffusion_remainder
    (D : ExteriorLROp ι) (A P P₀ : ℕ→ExteriorLROp ι)
    (Ω : ExteriorSpinHilbert ι) (N : ℕ) (d e : ℝ) (hd : 0≤d) (he : 0≤e)
    (c : ℕ→ℝ) (hc : ∀j,0≤c j) (hcSum : Summable c)
    (hΩ : ‖Ω‖≤1) (hA : ∀j,‖A j‖≤c j) (hP : ∀j,‖1+P j‖≤2)
    (hCont : ∀j,‖1-P j‖≤1)
    (hStatic : ∀j<N,‖P₀ j-P j‖≤d)
    (hFar : ∀j<N,‖exteriorTiltCLMComm (P₀ j) D‖≤e)
    (hFix : ∀j<N,P₀ j Ω=Ω) :
    let F j := ((1+P j)*A j*(1-P j)) (D Ω)
    ‖∑'j,F j‖≤
      (2*d*(∑ j∈Finset.range N,c j)+2*(∑'j,c (j+N)))*‖D Ω‖+
        2*e*(∑ j∈Finset.range N,c j) := by
  intro F
  have hFactor (j : ℕ) : ‖F j‖≤2*c j*‖(1-P j) (D Ω)‖ := by
    change ‖(1+P j) (A j ((1-P j) (D Ω)))‖≤_
    apply ((1+P j).le_opNorm _).trans
    calc
      _ ≤ 2*(c j*‖(1-P j) (D Ω)‖) :=
        mul_le_mul (hP j)
          (((A j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA j) (norm_nonneg _)))
          (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hAll (j : ℕ) : ‖F j‖≤2*c j*‖D Ω‖ := by
    apply (hFactor j).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity [hc j])
    have h := mul_le_mul_of_nonneg_right (hCont j) (norm_nonneg (D Ω))
    rw [one_mul] at h
    exact ((1-P j).le_opNorm _).trans h
  have hLo (j : ℕ) (hj : j<N) : ‖F j‖≤2*c j*(d*‖D Ω‖+e) := by
    apply (hFactor j).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity [hc j])
    rw [exterior_tilted_filter_split D (P j) (P₀ j) Ω (hFix j hj)]
    apply (norm_sub_le ..).trans
    have hfirst := ((P₀ j-P j).le_opNorm (D Ω)).trans
      (mul_le_mul_of_nonneg_right (hStatic j hj) (norm_nonneg _))
    have hsecond := ((exteriorTiltCLMComm (P₀ j) D).le_opNorm Ω).trans
      ((mul_le_mul (hFar j hj) hΩ (norm_nonneg _) he).trans_eq (mul_one e))
    exact add_le_add hfirst hsecond
  have hs : Summable (fun j=>‖F j‖) := ((hcSum.mul_left 2).mul_right ‖D Ω‖).of_nonneg_of_le
    (fun j=>norm_nonneg _) hAll
  have hsTail : Summable (fun j=>‖F (j+N)‖) := (summable_nat_add_iff N).2 hs
  have hcTail : Summable (fun j=>c (j+N)) := (summable_nat_add_iff N).2 hcSum
  have hTail : ‖∑'j,F (j+N)‖≤2*(∑'j,c (j+N))*‖D Ω‖ := by
    apply (norm_tsum_le_tsum_norm hsTail).trans
    have h := hsTail.tsum_le_tsum (fun j=>hAll (j+N)) ((hcTail.mul_left 2).mul_right ‖D Ω‖)
    simpa only [tsum_mul_right,tsum_mul_left] using h
  have hPre : ‖∑j∈Finset.range N,F j‖≤2*(∑j∈Finset.range N,c j)*(d*‖D Ω‖+e) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑j∈Finset.range N,2*c j*(d*‖D Ω‖+e) :=
        Finset.sum_le_sum (fun j hj=>hLo j (Finset.mem_range.mp hj))
      _ = _ := by simp only [Finset.sum_mul,Finset.mul_sum]
  rw [←hs.of_norm.sum_add_tsum_nat_add N]
  exact ((norm_add_le ..).trans (add_le_add hPre hTail)).trans_eq (by ring)

end TFIMCKG
