module
public import TFIMCKG.ExteriorPhysicalHeatIdentification
public import TFIMCKG.ExteriorThermalSourceCompression
public import TFIMCKG.ExteriorDoubledCutEnvelope
public import TFIMCKG.TransportOrderedProduct

/-! Match the CKG suffix used in the exact iterate with the physical
heat estimate, and control the dyadic ratio of quartic heat clocks. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

theorem exterior_filter_suffix_range' {A : Type*} [Ring A]
    (P : ℕ→A) (k m : ℕ) :
    transportFilterSuffix P k (k+1+m)=((List.range' (k+1) m).map P).prod := by
  induction m with
  | zero => simp [transportFilterSuffix]
  | succ m ih =>
    rw [show k+1+(m+1)=k+1+m+1 by omega,transportFilterSuffix,
      ite_eq_left (by omega : k<k+1+m),ih,List.range'_concat,List.map_append,List.prod_append]
    simp

theorem exterior_prod_clm_apply_foldr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ℕ→(E→L[ℂ]E)) (l : List ℕ) (z : E) :
    ((l.map P).prod) z=l.foldr (fun i y=>P i y) z := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ContinuousLinearMap.mul_apply,ih]

theorem exterior_tfim_doubled_heat_suffix_norm (L : ℕ) (b : Boundary) (K g : ℝ)
    (B : ℕ→Finset (Site L)) (hB : Monotone B) (t : ℕ→ℝ) (ht : ∀j,0<t j)
    (k j : ℕ) (hkj : k<j) :
    let hQ := hamiltonian_isHermitian L b K g
    let P a := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (B a)) (t a)
    ‖(P k-1)*transportFilterSuffix P k (j+1)‖≤Real.sqrt (t k/(2*Real.exp 1*t j)) := by
  intro hQ P
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  let u := (List.range' (k+1) (j-(k+1))).foldr (fun i y=>P i y) (P j z)
  have h := exterior_tfim_doubled_heat_ordered_suffix L b K g B hB t ht k j hkj z
  change ‖u-P k u‖≤_ at h
  have hu : (transportFilterSuffix P k (j+1)) z=u := by
    have hj : j+1=k+1+(j-k) := by omega
    rw [hj,exterior_filter_suffix_range' P k (j-k),
      show j-k=j-(k+1)+1 by omega,List.range'_concat,
      show k+1+1*(j-(k+1))=j by omega,List.map_append,List.map_singleton,List.prod_append]
    simp only [List.prod_singleton,ContinuousLinearMap.mul_apply,exterior_prod_clm_apply_foldr]
    rfl
  change ‖P k ((transportFilterSuffix P k (j+1)) z)-
    (transportFilterSuffix P k (j+1)) z‖≤_
  rw [hu,norm_sub_rev]
  exact h

theorem exterior_quartic_clock_ratio {R r c : ℝ} (hr : 0≤r) (hR : 2*r≤R) (hc : 4≤c) :
    Real.sqrt (Real.exp (c*(1+r)^4)/(2*Real.exp 1*Real.exp (c*(1+R)^4)))≤
      Real.exp (-R/2) := by
  have hR₀ : 0≤R := by linarith only [hr,hR]
  have hrr : r≤R := by linarith only [hr,hR]
  have h4 := pow_le_pow_left₀ hr hrr 4
  have h3 := pow_le_pow_left₀ hr hrr 3
  have h2 := pow_le_pow_left₀ hr hrr 2
  have hh : R-r≤(1+R)^4-(1+r)^4 := by
    nlinarith only [h4,h3,h2,hrr]
  have hδ : R/2≤(1+R)^4-(1+r)^4 := by linarith only [hh,hR]
  have hδ₀ : 0≤(1+R)^4-(1+r)^4 := (by positivity : 0≤R/2).trans hδ
  have hbig : R≤c*((1+R)^4-(1+r)^4) := by
    have hd := mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ)≤4)
    have hf := mul_le_mul_of_nonneg_right hc hδ₀
    linarith only [hd,hf,hR₀]
  have hden : Real.exp (c*(1+R)^4)≤2*Real.exp 1*Real.exp (c*(1+R)^4) := by
    have h₁ : (1:ℝ)≤2*Real.exp 1 := by
      have h₂ : 1≤Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
      linarith only [h₂]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
  apply (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden)).trans
  rw [←Real.exp_sub,exterior_sqrt_exp_half]
  apply Real.exp_le_exp.mpr
  linarith only [hbig]

end TFIMCKG
