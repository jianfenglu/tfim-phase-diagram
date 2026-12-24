module
public import TFIMCKG.CriticalWindowFKInterpolation
public import TFIMCKG.CriticalPeriodicExit
public import TFIMCKG.ClassicalCriticalIntercept
/-! Literal finite-volume coupling interpolation for the Born correlation.
Positive field uses the true Trotter seam; at zero field the physical
equal-time Ising graph is used instead, never a singular temporal coupling. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

private theorem wind_three {P J : ℝ} (hP : 0<P) (hPJ : P≤J) (hhalf : J≤2*P) :
    let Q:=J^2/P; J≤Q ∧ J^2=P*Q ∧ Q-P≤3*(J-P) := by
  intro Q
  have hJ : 0≤J := hP.le.trans hPJ
  refine ⟨(le_div_iff₀ hP).2 (by nlinarith [mul_nonneg hJ (sub_nonneg.mpr hPJ)]),by dsimp [Q];field_simp,?_⟩
  have hs:=mul_nonneg (sub_nonneg.mpr hPJ) (sub_nonneg.mpr hhalf)
  change J^2/P-P≤_
  rw [sub_le_iff_le_add,div_le_iff₀ hP]
  nlinarith only [hs]

private theorem wind_spatial_total {L M : ℕ} (b : Boundary) (P Q g : ℝ) :
    (∑ e : FKTrotterEdge L M b,2*(fkTrotterCoupling Q g e-fkTrotterCoupling P g e)) =
      2*(Q-P)*((bonds L b).card:ℝ) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [fkTrotterCoupling]
  field_simp

private theorem wind_classical_born (L : ℕ) (b : Boundary) (J : ℝ) (x y : Site L) :
    criticalBornCorrelation L b J 0 x y =
      fkFreeAverage (fun e : {e // e∈bonds L b} => (fkSpatialEdgePair e).1)
        (fun e=>(fkSpatialEdgePair e).2) (fun _=>J)
        (fun a=>if fkIntrinsicConnected (fun e : {e // e∈bonds L b} => (fkSpatialEdgePair e).1)
          (fun e=>(fkSpatialEdgePair e).2) a x y then 1 else 0) := by
  let src : {e // e∈bonds L b}→Site L:=fun e=>(fkSpatialEdgePair e).1
  let dst : {e // e∈bonds L b}→Site L:=fun e=>(fkSpatialEdgePair e).2
  let F (s : SpinConfig (Site L)):=spin (s x)*spin (s y)
  have h:=orderedGibbsBornExpectation_classical_eq_fkJoint L b J F
  have h' := (fkSpinExpectation_eq_joint src dst (fun _=>J) F).symm
  exact h.trans (h'.trans (fkFreeSpin_twoPoint_eq_connection src dst (fun _=>J) x y))

/-- Uniform under time refinement; at fixed spatial volume this inequality
has no hidden dependence on the number of Trotter time slices. -/
theorem criticalWindow_trotter_event {L M : ℕ} (b : Boundary) {P J g : ℝ}
    (hP : 0<P) (hPJ : P≤J) (hhalf : J≤2*P) (hg : 0<g)
    (f : (FKTrotterEdge L M b→Bool)→ℝ) (hf : ∀w,0≤f w) (h1 : ∀w,f w≤1) :
    (fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling J g) f)^2≤
      Real.exp (6*(J-P)*((bonds L b).card:ℝ)) *
        fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling P g) f := by
  let Q:=J^2/P
  obtain ⟨hJQ,hgeom,hcost⟩:=wind_three hP hPJ hhalf
  have hinter:=window_fkAverage_geometric fkTrotterSrc fkTrotterDst
    (fkTrotterCoupling P g) (fkTrotterCoupling J g) (fkTrotterCoupling Q g)
    (fkTrotterCoupling_nonneg hP.le hg)
    (fun e=>by cases e <;> simp only [fkTrotterCoupling,le_refl];gcongr)
    (fun e=>by cases e <;> simp only [fkTrotterCoupling,le_refl]; exact div_le_div_of_nonneg_right hJQ (by positivity))
    (fun e=>by cases e with
     | inl z => simp only [fkTrotterCoupling];rw [div_pow,hgeom];ring
     | inr z => simp [fkTrotterCoupling,pow_two]) f hf h1
  rw [wind_spatial_total] at hinter
  apply hinter.trans
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
  · apply div_nonneg (Finset.sum_nonneg (fun w _=>mul_nonneg
      (fkFreeBondMarginal_nonneg _ _ _ (fkTrotterCoupling_nonneg hP.le hg) w) (hf w)))
      (fkFreePartition_pos _ _ _ (fkTrotterCoupling_nonneg hP.le hg)).le
  · have h:=mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (α:=ℝ) (bonds L b).card)
    dsimp only [Q];linarith

/-- The unperturbed two-point signal squared survives to the
neighboring disordered parameter with only the exponential physical-volume
fee. This includes the classical intercept exactly. -/
theorem criticalBornCorrelation_disordered_window {L : ℕ} (b : Boundary) {P J g : ℝ}
    (hP : 0<P) (hPJ : P≤J) (hhalf : J≤2*P) (hg : 0≤g) (x y : Site L) :
    (criticalBornCorrelation L b J g x y)^2 ≤ Real.exp (6*(J-P)*((bonds L b).card:ℝ)) *
      criticalBornCorrelation L b P g x y := by
  rcases hg.eq_or_lt with hz|hg
  · subst g
    let src : {e // e∈bonds L b}→Site L:=fun e=>(fkSpatialEdgePair e).1
    let dst : {e // e∈bonds L b}→Site L:=fun e=>(fkSpatialEdgePair e).2
    let f (a : {e // e∈bonds L b}→Bool):ℝ:= if fkIntrinsicConnected src dst a x y then 1 else 0
    let Q:=J^2/P
    obtain ⟨hJQ,hgeom,hcost⟩:=wind_three hP hPJ hhalf
    have h:=window_fkAverage_geometric src dst (fun _=>P) (fun _=>J) (fun _=>Q)
      (fun _=>hP.le) (fun _=>hPJ) (fun _=>hJQ) (fun _=>hgeom) f
      (fun a=>by dsimp [f];split <;> norm_num) (fun a=>by dsimp [f];split <;> norm_num)
    rw [wind_classical_born,wind_classical_born]
    apply h.trans
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    · apply div_nonneg (Finset.sum_nonneg (fun w _=>mul_nonneg
        (fkFreeBondMarginal_nonneg _ _ _ (fun _=>hP.le) w) (by dsimp [f];split <;> norm_num)))
        (fkFreePartition_pos _ _ _ (fun _=>hP.le)).le
    · simp [nsmul_eq_mul]
      have h':=mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (α:=ℝ) (bonds L b).card)
      dsimp only [Q];linarith
  · have hHi := fkTrotterSameTimeConnection_tendsto L b J g hg x y
    have hLo := fkTrotterSameTimeConnection_tendsto L b P g hg x y
    apply le_of_tendsto_of_tendsto (hHi.pow 2) (hLo.const_mul _)
    apply Filter.Eventually.of_forall;intro M
    exact criticalWindow_trotter_event b hP hPJ hhalf hg _ (fun a=>by split <;> norm_num) (fun a=>by split <;> norm_num)

end TFIMCKG

