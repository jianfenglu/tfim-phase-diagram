module
public import TFIMCKG.DisorderedStoppingEvents
public import TFIMCKG.DisorderedStoppingAbsorption
/-! With stopping on the actual dependence cardinality, survival at
half time suffices for a small nonconstant stop; the padded count
need not itself be small. Once the readout has been realized,
the two events and the normalized variation give the claimed
exponential estimate, with no discarded factor in the complex bill. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem disorderedStoppingForest_actualSupport_bill (b n k : ℕ) (p t z ε a B : ℝ)
    (hp : 0≤p) (hp1 : p≤1) (ht : 1≤t) (htz : t≤z)
    (hGate : t*((1-p)+p*z^b)≤z) (hε : 0≤ε) (ha : 0≤a) (hB : 0≤B)
    (F : DisorderedGWForest b n k→ℂ)
    (hF : ∀ w, ‖F w‖ ≤
      a*(if (0<disorderedGWForestGeneration b n k (n/2) w) then 1 else 0) +
      B*(if disorderedGWLargeLateEvent ε w then 1 else 0)) :
    ‖∑ w,(disorderedGWForestWeight b n k p w:ℂ)*F w‖ ≤
      (k:ℝ)*(p*(b:ℝ))^(n/2)*a +
      z^k*Real.exp (-(ε*Real.log t)*(n:ℝ)*((n/2:ℕ):ℝ))*B := by
  let q := disorderedGWForestWeight b n k p
  have hq := disorderedGWForestWeight_nonneg b n k p hp hp1
  apply (norm_sum_le _ _).trans
  have h :
      (∑ w,‖(q w:ℂ)*F w‖) ≤ ∑ w,q w*
        (a*(if (0<disorderedGWForestGeneration b n k (n/2) w) then 1 else 0)+
         B*(if disorderedGWLargeLateEvent ε w then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro w _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hq w)]
    exact mul_le_mul_of_nonneg_left (hF w) (hq w)
  apply h.trans
  have hSmall := disorderedGWForestGeneration_survival b n k (n/2) (by omega) p hp hp1
  have hLarge := disorderedGWLargeLate_mass (b:=b) (d:=n) (k:=k) ε p t z hε hp hp1 ht htz hGate
  have hMs : (∑ w,q w*(a*(if (0<disorderedGWForestGeneration b n k (n/2) w) then 1 else 0))) =
      (∑ w∈Finset.univ.filter ((fun w=>0<disorderedGWForestGeneration b n k (n/2) w)),q w)*a := by
    simp_rw [mul_ite,mul_one,mul_zero,←Finset.sum_filter,←Finset.sum_mul]
  have hMl : (∑ w,q w*(B*(if disorderedGWLargeLateEvent ε w then 1 else 0))) =
      (∑ w∈Finset.univ.filter (disorderedGWLargeLateEvent ε),q w)*B := by
    simp_rw [mul_ite,mul_one,mul_zero,←Finset.sum_filter,←Finset.sum_mul]
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [hMs,hMl]
  apply add_le_add (mul_le_mul_of_nonneg_right hSmall ha)
  apply mul_le_mul_of_nonneg_right _ hB
  apply hLarge.trans
  have hReal : (ε*(n:ℝ)*((n/2:ℕ):ℝ))≤(⌈ε*(n:ℝ)*((n/2:ℕ):ℝ)⌉₊:ℝ) := Nat.le_ceil _
  have ht' : 0<t := zero_lt_one.trans_le ht
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans (ht.trans htz)) _)
  rw [←Real.rpow_natCast,←Real.rpow_neg ht'.le,Real.rpow_def_of_pos ht']
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_nonneg ht
  exact (by nlinarith only [mul_le_mul_of_nonneg_left hReal hlog])
end TFIMCKG
