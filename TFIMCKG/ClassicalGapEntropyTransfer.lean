module
public import TFIMCKG.ClassicalMLSIEquivalence

/-! A logarithmic, not inverse-mass, loss when passing from finite classical
heat-bath Poincaré to MLSI.  This is the reduction needed to import a
polynomial classical critical *spectral gap* rather than an MLSI assumption. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

private theorem scalar_entropy_sqrt_cost {x B : ℝ} (hx : 0<x) (hB : 0≤B)
    (hlog : Real.log (x^2) ≤ B) :
    x^2*Real.log (x^2)-x^2+1 ≤ (5+4*B)*(x-1)^2 := by
  by_cases hsmall : x≤2
  · rw [Real.log_pow]
    have hh := Real.log_le_sub_one_of_pos hx
    calc
      _ ≤ x^2*(2*(x-1))-x^2+1 := by push_cast; gcongr
      _ = (2*x+1)*(x-1)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have hsq : x^2≤4*(x-1)^2 := by nlinarith [mul_nonneg (by linarith : 0≤x-2) (by linarith : 0≤3*x-2)]
    have h₁:=mul_le_mul_of_nonneg_left hlog (sq_nonneg x)
    have h₂:=mul_le_mul_of_nonneg_right hsq hB
    nlinarith only [h₁,h₂,sq_nonneg (x-1),show 1≤x^2 by nlinarith [sq_nonneg (x-1)]]

private theorem scalar_sqrt_log_edge_ordered {x y : ℝ} (hy : 0<y) (hxy : y≤x) :
    (x-y)^2 ≤ (x^2-y^2)*(Real.log (x^2)-Real.log (y^2)) := by
  have hx := hy.trans_le hxy
  have ha:=Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at ha
  have hlog : x-y ≤ x*(Real.log x-Real.log y) := by
    have hb : (Real.log y-Real.log x+1)*x ≤ y := (le_div_iff₀ hx).mp (by linarith)
    nlinarith
  have hlog0 := sub_nonneg.mpr (Real.log_le_log hy hxy)
  calc
    _ ≤ (x-y)*(x*(Real.log x-Real.log y)) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hxy)
    _ ≤ (x-y)*((x+y)*(2*(Real.log x-Real.log y))) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hxy)
      nlinarith [mul_nonneg (by linarith : 0≤x+2*y) hlog0]
    _ = _ := by simp only [Real.log_pow,Nat.cast_ofNat]; ring

private theorem scalar_sqrt_log_edge {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (Real.sqrt a-Real.sqrt b)^2 ≤ (a-b)*(Real.log a-Real.log b) := by
  rcases le_total (Real.sqrt b) (Real.sqrt a) with h|h
  · simpa only [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le] using
      scalar_sqrt_log_edge_ordered (Real.sqrt_pos.mpr hb) h
  · have hh:=scalar_sqrt_log_edge_ordered (Real.sqrt_pos.mpr ha) h
    rw [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le] at hh
    nlinarith only [hh]

theorem classical_heatBath_Poincare_to_MLSI {L : ℕ} (b : Boundary) (K lam B : ℝ)
    (hlam : 0≤lam) (hB : 0≤B) (hfloor : ∀i : ClassicalConfiguration L,-Real.log (classicalGibbsProb b K i)≤B)
    (hP : HasClassicalHeatBathPoincare (L:=L) b K lam) :
    HasClassicalHeatBathMLSI (L:=L) b K (lam/(2*(5+4*B))) := by
  intro f hf h1
  let π : ClassicalConfiguration L → ℝ:=classicalGibbsProb b K
  let g (i : ClassicalConfiguration L):= Real.sqrt (f i)
  let m:=∑i,π i*g i
  let A:=5+4*B
  have hA : 0<A:=by dsimp [A]; linarith
  have hπ (i : ClassicalConfiguration L) : 0<π i := classicalGibbsProb_pos b K i
  have hpm : ∑i,π i=1 := sum_classicalGibbsProb L b K
  have hg (i : ClassicalConfiguration L) : 0<g i := Real.sqrt_pos.mpr (hf i)
  have hsq (i : ClassicalConfiguration L) : g i^2=f i := Real.sq_sqrt (hf i).le
  have hm : 0≤m := Finset.sum_nonneg fun i _ => mul_nonneg (hπ i).le (hg i).le
  have hmean : (∑ i,π i*(g i-m))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hpm,one_mul,m,sub_self]
  have hnorm : ∑ i,π i*g i^2=1 := by simp_rw [hsq]; exact h1
  have hshift (a : ℝ) : (∑i,π i*(g i-a)^2)=1-2*a*m+a^2 := by
    calc
      _ = ∑ i,(π i*g i^2-2*a*(π i*g i)+π i*a^2) := by apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,hnorm,hpm]; ring
  have hvar : (∑i,π i*(g i-m)^2)=1-m^2 := by rw [hshift]; ring
  have hvar0 : 0≤1-m^2 := hvar ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (hπ i).le (sq_nonneg _))
  have hm1 : m≤1 := by nlinarith [sq_nonneg (m-1)]
  have hsum : (∑i,π i*(g i-1)^2) ≤ 2*(∑i,π i*(g i-m)^2) := by
    rw [hshift,hvar]; nlinarith [mul_nonneg hm (sub_nonneg.mpr hm1)]
  have hEnt : classicalRelativeEntropy π f ≤ (2*A)*(∑i,π i*(g i-m)^2) := by
    have hlog (i : ClassicalConfiguration L) : Real.log ((g i)^2) ≤ B := by
      rw [hsq]
      have hsingle : π i*f i≤1 := by
        rw [←h1]
        exact Finset.single_le_sum (fun j _ => mul_nonneg (hπ j).le (hf j).le) (Finset.mem_univ _)
      have hlog' := Real.log_le_log (mul_pos (hπ i) (hf i)) hsingle
      rw [Real.log_mul (hπ i).ne' (hf i).ne',Real.log_one] at hlog'
      exact (show Real.log (f i)≤ -Real.log (π i) by linarith).trans (hfloor i)
    have hd (i : ClassicalConfiguration L) := scalar_entropy_sqrt_cost (hg i) hB (hlog i)
    calc
      _ = (∑ i,π i*(g i^2*Real.log (g i^2)-g i^2+1)) := by
        simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,hpm,hsq]
        change _ = (∑i,π i*(f i*Real.log (f i)))-(∑i,π i*f i)+1
        rw [h1]
        simp [classicalRelativeEntropy,mul_assoc]
      _ ≤ ∑ i,π i*(A*(g i-1)^2) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (hπ i).le
      _ = A*(∑i,π i*(g i-1)^2) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ _ := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hsum hA.le).trans_eq (by ring)
  have hE := hP (fun i => g i-m) hmean
  have hEdge : classicalDirichlet π (classicalHBRate b K) (fun i => g i-m) ≤
    classicalLogEdgeForm π (classicalHBRate b K) f := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro i _
    rw [sub_sub_sub_cancel_right,mul_assoc (π i*_)]
    exact mul_le_mul_of_nonneg_left (scalar_sqrt_log_edge (hf _) (hf _))
      (mul_nonneg (hπ i).le (classicalHeatBathFlipRate_pos _).le)
  change lam*(∑ i,π i*(g i-m)^2) ≤ _ at hE
  change lam/(2*A)*classicalRelativeEntropy π f≤classicalLogEdgeForm π (classicalHBRate b K) f
  have hfee : 0<2*A := by positivity
  calc
    _ ≤ lam/(2*A)*((2*A)*(∑ i,π i*(g i-m)^2)) :=
      mul_le_mul_of_nonneg_left hEnt (div_nonneg hlam hfee.le)
    _ = lam*(∑ i,π i*(g i-m)^2) := by field_simp
    _ ≤ _ := hE.trans hEdge

end TFIMCKG

