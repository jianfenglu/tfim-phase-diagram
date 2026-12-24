module
public import TFIMCKG.DisorderedSeamReadoutBound
/-! The uniform supported-observation ratio for nonnegative local
transfers; the lower mass cancels the matrix dimension exactly. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators Matrix

variable {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]

theorem disorderedSeamReadout_ratio (M : ℕ)
    (A : Fin (M+1)→Matrix B B ℝ) (O : Matrix B B ℂ)
    (a q : ℝ) (ha : 0<a) (hq : 0≤q)
    (hEntries : ∀ j i k,0≤A j i k) (hRow : ∀ j i,(∑ k,A j i k)≤q)
    (hDiag : ∀ j i,a≤A j i i) (hObs : ∀ i k,‖O i k‖≤1) :
    let T := ((List.finRange (M+1)).map (fun j=>(A j).map Complex.ofReal)).prod
    T.trace≠0 ∧ ‖(O*T).trace/T.trace‖≤(q/a)^(M+1) := by
  intro T
  have hL : (Fintype.card B:ℝ)*a^(M+1)≤T.trace.re := by
    apply disorderedSeamReadout_trace_lower M (fun j=>(A j).map Complex.ofReal) a ha.le
    · exact fun j i k=>⟨_,hEntries j i k,rfl⟩
    · simpa only [Matrix.map_apply,Complex.ofReal_re] using hDiag
  have hM : 0<(Fintype.card B:ℝ)*a^(M+1) :=
    mul_pos (by exact_mod_cast Fintype.card_pos) (pow_pos ha _)
  have hT : 0<T.trace.re := hM.trans_le hL
  refine ⟨fun h=>by rw [h,Complex.zero_re] at hT; exact (lt_irrefl _) hT,?_⟩
  have hUpper : ‖(O*T).trace‖≤(Fintype.card B:ℝ)*q^(M+1) :=
    disorderedSeamReadout_marked_upper M A O q hq hEntries hRow hObs
  have hTrace : (Fintype.card B:ℝ)*a^(M+1)≤‖T.trace‖ :=
    hL.trans (Complex.re_le_norm _)
  rw [norm_div]
  calc
    _ ≤ ((Fintype.card B:ℝ)*q^(M+1))/((Fintype.card B:ℝ)*a^(M+1)) :=
      div_le_div₀ (by positivity) hUpper hM hTrace
    _ = _ := by rw [mul_div_mul_left _ _ (ne_of_gt (show (0:ℝ)<Fintype.card B by exact_mod_cast Fintype.card_pos)),
      div_pow]

end TFIMCKG
