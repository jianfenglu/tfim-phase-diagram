module
public import TFIMCKG.ExteriorTiltLRComm

/-! Norm-stable reinstatement of the removed short-step boundary source in
A (6.7). The perturbation size appears as a coefficient of the actual
defect, not as a free additive O(m) term. Tilt-size independence is
preserved: the suppliers are norms and commutators of the reinstatement
propagator, not the norm of the unbounded exterior field. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exterior_tilt_reinstate_direct
    (D B A A₀ : ExteriorLROp ι) (ψ₀ : ExteriorSpinHilbert ι)
    (u ε δ δ' M : ℝ)
    (hu : 0≤u) (hus : u≤1/2) (hε : 0≤ε) (hδ : 0≤δ) (hM : 0≤M)
    (hψ : ‖ψ₀‖≤1) (hψ' : ‖B ψ₀‖≤1)
    (hB : ‖B-1‖≤u) (hBD : ‖exteriorTiltCLMComm D B‖≤u*δ)
    (hA : ‖A-A₀‖≤u) (hA₀ : ‖A₀‖≤M)
    (hDA : ‖exteriorTiltCLMComm D A‖≤δ')
    (hScreen : ‖A₀ (D ψ₀)‖≤ε*‖D ψ₀‖+δ) :
    let ψ := B ψ₀
    ‖D (A ψ)‖≤(2*(ε+M*u)+u)*‖D ψ‖+
      (2*(ε+M*u)*u+1+M*u)*δ+δ' := by
  intro ψ
  have he : D ψ-D ψ₀=((B-1) (D ψ₀))+(exteriorTiltCLMComm D B) ψ₀ := by
    change D (B ψ₀)-D ψ₀=(B (D ψ₀)-D ψ₀)+(D (B ψ₀)-B (D ψ₀))
    abel
  have hmove : ‖D ψ-D ψ₀‖≤u*‖D ψ₀‖+u*δ := by
    rw [he]
    apply (norm_add_le ..).trans
    exact add_le_add (((B-1).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
      (((exteriorTiltCLMComm D B).le_opNorm _).trans
        ((mul_le_mul hBD hψ (norm_nonneg _) (mul_nonneg hu hδ)).trans_eq (mul_one _)))
  have hbase : ‖D ψ₀‖≤2*‖D ψ‖+2*u*δ := by
    have h : ‖D ψ₀‖≤‖D ψ‖+‖D ψ-D ψ₀‖ := by
      calc
        _ = ‖D ψ-(D ψ-D ψ₀)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le ..
    have hh := mul_le_mul_of_nonneg_right hus (norm_nonneg (D ψ₀))
    linarith only [h,hmove,hh]
  have hAdec : A (D ψ)=A₀ (D ψ₀)+(A-A₀) (D ψ)+A₀ (D ψ-D ψ₀) := by
    change A (D ψ)=A₀ (D ψ₀)+(A (D ψ)-A₀ (D ψ))+A₀ (D ψ-D ψ₀)
    rw [map_sub]
    abel
  have hAlocal : ‖A (D ψ)‖≤‖A₀ (D ψ₀)‖+u*‖D ψ‖+M*‖D ψ-D ψ₀‖ := by
    rw [hAdec]
    refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add le_rfl ?_)) ?_)
    · exact ((A-A₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    · exact (A₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA₀ (norm_nonneg _))
  have hpre : ‖A (D ψ)‖≤(ε+M*u)*‖D ψ₀‖+u*‖D ψ‖+(1+M*u)*δ := by
    calc
      _ ≤ (ε*‖D ψ₀‖+δ)+u*‖D ψ‖+M*(u*‖D ψ₀‖+u*δ) :=
        hAlocal.trans (add_le_add (add_le_add hScreen le_rfl) (mul_le_mul_of_nonneg_left hmove hM))
      _ = _ := by ring
  have hpost : ‖A (D ψ)‖≤(2*(ε+M*u)+u)*‖D ψ‖+(2*(ε+M*u)*u+1+M*u)*δ := by
    calc
      _ ≤ (ε+M*u)*(2*‖D ψ‖+2*u*δ)+u*‖D ψ‖+(1+M*u)*δ :=
        hpre.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbase (by positivity)) le_rfl) le_rfl)
      _ = _ := by ring
  have hDAdec : D (A ψ)=A (D ψ)+(exteriorTiltCLMComm D A) ψ := by
    change D (A ψ)=A (D ψ)+(D (A ψ)-A (D ψ))
    abel
  have hd' : 0≤δ' := (norm_nonneg _).trans hDA
  rw [hDAdec]
  apply (norm_add_le ..).trans (add_le_add hpost ?_)
  exact ((exteriorTiltCLMComm D A).le_opNorm _).trans
    ((mul_le_mul hDA hψ' (norm_nonneg _) hd').trans_eq (mul_one _))

end TFIMCKG
