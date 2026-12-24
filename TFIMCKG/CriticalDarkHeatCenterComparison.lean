module
public import TFIMCKG.CriticalDissipativeCenterDuhamel
public import TFIMCKG.CriticalDarkParentLift

/-! The real cross matrix element of the dark heat semigroup is
controlled by the exact local observable dynamics and the action of
the center-restricted parent on the other vector. Commutator-only
propagation would not give this matrix-element estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set NormedSpace
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem criticalDarkHeat_remote_action
    (P : H→L[ℂ]H) (Y : H) (t : ℝ) (ht : 0≤t)
    (hC : ∀u : ℝ,0≤u→‖exp (u•(-P))‖≤1) :
    ‖exp (t•(-P)) Y-Y‖≤t*‖P Y‖ := by
  let f (u : ℝ) := exp (u•(-P)) Y
  let E := (ContinuousLinearMap.apply ℂ H Y).restrictScalars ℝ
  have hd (u : ℝ) : HasDerivAt f (exp (u•(-P)) ((-P) Y)) u :=
    E.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const (-P) u)
  have hb (u : ℝ) (hu : u∈Ico 0 t) : ‖exp (u•(-P)) ((-P) Y)‖≤‖P Y‖ := by
    exact ((exp (u•(-P))).le_opNorm _).trans
      (by simpa only [neg_apply,norm_neg,one_mul] using
        mul_le_mul_of_nonneg_right (hC u hu.1) (norm_nonneg ((-P) Y)))
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u (_ : u∈Icc 0 t)=>(hd u).hasDerivWithinAt) hb t ⟨ht,le_rfl⟩
  simpa [f,mul_comm] using h

theorem criticalDarkHeat_cross_move_bound
    (P Q : H→L[ℂ]H) (D R : (H→L[ℂ]H)→L[ℂ](H→L[ℂ]H))
    (Ω : H) (A B : H→L[ℂ]H) (t δ : ℝ) (ht : 0≤t)
    (hFull : exp (t•R) B Ω=exp (t•(-P)) (B Ω))
    (hNear : exp (t•D) B Ω=exp (t•(-Q)) (B Ω))
    (hObs : ‖exp (t•R) B-exp (t•D) B‖≤δ)
    (hSym : (exp (t•(-Q))).IsSymmetric)
    (hQ : ∀u : ℝ,0≤u→‖exp (u•(-Q))‖≤1) :
    ‖inner ℂ (A Ω) (exp (t•(-P)) (B Ω))-inner ℂ (A Ω) (B Ω)‖≤
      ‖A Ω‖*(δ*‖Ω‖)+(t*‖Q (A Ω)‖)*‖B Ω‖ := by
  let X := A Ω
  let Y := B Ω
  let U := exp (t•R) B
  let V := exp (t•D) B
  let W := exp (t•(-Q))
  have hFirst : ‖inner ℂ X (U Ω)-inner ℂ X (V Ω)‖≤‖X‖*(δ*‖Ω‖) := by
    rw [←inner_sub_right]
    change ‖inner ℂ X ((U-V) Ω)‖≤_
    apply (norm_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_left
      (((U-V).le_opNorm _).trans (mul_le_mul_of_nonneg_right hObs (norm_nonneg _))) (norm_nonneg _)
  have hSecond : ‖inner ℂ X (V Ω)-inner ℂ X Y‖≤(t*‖Q X‖)*‖Y‖ := by
    have hS : inner ℂ (W X) Y=inner ℂ X (W Y) := hSym X Y
    rw [show V Ω=W Y from hNear,←hS,←inner_sub_left]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (criticalDarkHeat_remote_action Q X t ht hQ) (norm_nonneg _))
  rw [←hFull]
  calc
    _ = ‖(inner ℂ X (U Ω)-inner ℂ X (V Ω))+(inner ℂ X (V Ω)-inner ℂ X Y)‖ := by
      dsimp [X,Y,U,V]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hFirst hSecond)

end TFIMCKG
