module
public import TFIMCKG.CriticalLogWindow
/-! # All-volume conditional critical CKG upper bound
Both boundary conditions and every size, including the finite exceptional
range of the explicit cut/filter parameter selection. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
theorem tfim_critical_gap_logSix_of_born_signal (K g c0 s0 : ℝ) (hc0 : 0<c0) (hs0 : 0<s0) :
    ∃ A : ℝ, 0<A ∧ ∀ (L : ℕ) (b : Boundary) (x y : Site L),
      c0*L ≤ ((tfimCutGraph L b).dist y x:ℝ) →
      s0/L ≤ |criticalBornCorrelation L b K g x y| →
      tfimGaussianKMSGap L b K g ≤ A*Real.log ((L:ℝ)+2)^6/(L:ℝ)^2 := by
  obtain ⟨A,hA,hlarge⟩ := critical_signal_log_six_eventually K g c0 s0 hc0 hs0
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hlarge
  let w := fun L : ℕ => Real.log ((L:ℝ)+2)^6/(L:ℝ)^2
  let raw := fun L : ℕ => max 0 (max (tfimGaussianKMSGap L .free K g) (tfimGaussianKMSGap L .periodic K g)/w L)
  let S := ∑ L∈Finset.range L₀, raw L
  have hraw (L : ℕ) : 0≤raw L := le_max_left .. 
  have hS : 0≤S := Finset.sum_nonneg (fun i _ => hraw i)
  refine ⟨A+S,by linarith,?_⟩
  intro L b x y hd hs
  by_cases hzero : L=0
  · subst L; exact Fin.elim0 x.1
  have hL : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hlog : 0<Real.log ((L:ℝ)+2) := Real.log_pos (by linarith)
  have hw : 0<w L := by dsimp [w]; positivity
  suffices hh : tfimGaussianKMSGap L b K g≤(A+S)*w L by
    simpa only [w,mul_div_assoc] using hh
  by_cases hbig : L₀≤L
  · have hh := hL₀ L hbig b x y hd hs
    exact (hh.trans_eq (by dsimp [w]; ring)).trans (mul_le_mul_of_nonneg_right (show A≤A+S by linarith) hw.le)
  · have hidx : L∈Finset.range L₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hbig)
    have hlocal : raw L≤S := Finset.single_le_sum (fun i _ => hraw i) hidx
    have hmax : tfimGaussianKMSGap L b K g ≤ max (tfimGaussianKMSGap L .free K g) (tfimGaussianKMSGap L .periodic K g) := by
      cases b with
      | free => exact le_max_left ..
      | periodic => exact le_max_right ..
    have hlocal' := (div_le_div_of_nonneg_right hmax hw.le).trans ((le_max_right _ _).trans hlocal)
    exact (div_le_iff₀ hw).mp (hlocal'.trans (by linarith))
end TFIMCKG
