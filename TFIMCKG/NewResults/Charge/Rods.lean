module

public import TFIMCKG.NewResults.Charge.Cycle
public import TFIMCKG.NewResults.Currents.Promotion

/-!
# Exact reserve cost of opening a set of rods

Appendix I.6.1, L4755. Test only the independent reserve, without
requiring the absence of a preexisting parity edge. Thus the price
is valid for every fixed pair of parity graphs on the mesh.
-/

public section
namespace TFIMCKG
open scoped Classical

theorem reserveWeight_on_set {E : Type} [Fintype E] [DecidableEq E] (J : E → ℝ) (S : Finset E) :
    orderedMeasuredEventMass (reserveWeight J) (fun ω => ∀ e ∈ S, ω e = true) =
      ∏ e ∈ S, Real.tanh (J e)^2 := by
  let f (e : E) (b : Bool) :=
    if e ∈ S → b = true then (if b then Real.tanh (J e)^2 else 1 - Real.tanh (J e)^2)
    else 0
  calc
    _ = ∑ ω : E → Bool, ∏ e, f e (ω e) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [f,Fintype.prod_ite_zero,reserveWeight]
      congr
    _ = ∏ e, ∑ b, f e b := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [← Fintype.prod_ite_mem S (fun e => Real.tanh (J e)^2)]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ S <;> simp [f,he]

theorem tanh_trotterTemporalIsing {t : ℝ} (ht : 0 < t) :
    Real.tanh (trotterTemporalIsing t) = Real.exp (-2*t) := by
  have hp : 0 < Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos _)
  have he (x : ℝ) : Real.tanh x = (1-Real.exp (-2*x))/(1+Real.exp (-2*x)) := by
    rw [Real.tanh_eq, ← mul_div_mul_left _ _ (Real.exp_pos (-x)).ne',mul_sub,mul_add,
      ← Real.exp_add,neg_add_cancel,Real.exp_zero,← Real.exp_add,show -x + -x = -2*x by ring]
  rw [he,trotterTemporalIsing,show -2 * (-(Real.log (Real.tanh t))/2) =
    Real.log (Real.tanh t) by ring,Real.exp_log hp,div_eq_iff (by positivity),he]
  field_simp
  ring

theorem reserveWeight_vertical {R E : Type} [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E] {g : ℝ}
    (hg : 0 < g) (M : ℕ) (J : E → ℝ) (S : Finset R) :
    orderedMeasuredEventMass (reserveWeight (graphFKCoupling M J g)) (allVertical S) =
      Real.exp (-4*g*S.card) := by
  let f : GraphFKVertex R M ↪ GraphFKEdge R E M := ⟨Sum.inr,Sum.inr_injective⟩
  let T := (S ×ˢ (Finset.univ : Finset (Fin (M+1)))).map f
  have ht : allVertical S = fun ω : GraphFKEdge R E M → Bool => ∀ e ∈ T, ω e = true := by
    funext ω
    simp [T,allVertical,f]
    grind
  rw [ht,reserveWeight_on_set,Finset.prod_map]
  have hu : Real.tanh (trotterTemporalIsing (g / (↑(M+1:ℕ):ℝ))) =
      Real.exp (-2 * (g / (↑(M+1:ℕ):ℝ))) := tanh_trotterTemporalIsing (by positivity)
  simp only [f,Function.Embedding.coeFn_mk,graphFKCoupling,hu,Finset.prod_const,
    Finset.card_product,Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul,Nat.cast_ofNat,
    Nat.cast_mul]
  congr 1
  field_simp
  ring

end TFIMCKG
