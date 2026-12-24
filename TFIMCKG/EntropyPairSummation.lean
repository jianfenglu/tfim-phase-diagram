module
public import TFIMCKG.RegionalEntropyEndpoints
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Rank-independent integration in Proposition 7.5: after the transported
number-operator estimate, the polynomial filter clocks and the C-D-L kernel
can be summed without an index-counting or volume cost. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped BigOperators

/-- Integrate finite-rank pair products in both variables. The pointwise
estimate is for the *joint sum*, never for independently maximized entries. -/
theorem entropy_integrated_pair_bound {ι : Type*} [Fintype ι] (f g : ι→ℝ→ℝ) (F G : ℝ→ℝ)
    (hf : ∀i,Integrable (f i)) (hg : ∀i,Integrable (g i)) (hF : Integrable F) (hG : Integrable G)
    (h : ∀t u,∑ i,f i t*g i u ≤ F t*G u) :
    ∑ i,(∫ t,f i t)*(∫ u,g i u) ≤ (∫ t,F t)*(∫ u,G u) := by
  have hi (t : ℝ) : ∑ i,f i t*(∫ u,g i u)≤ F t*(∫ u,G u) := by
    have h₁ (i : ι) : Integrable (fun u=>f i t*g i u) := (hg i).const_mul _
    have h₂ : Integrable (fun u=>∑ i,f i t*g i u) := integrable_finsetSum _ (fun i _ => h₁ i)
    have hh := integral_mono h₂ (hG.const_mul (F t)) (h t)
    simpa only [integral_finsetSum _ (fun i _ => h₁ i),integral_const_mul] using hh
  have h₁ (i : ι) : Integrable (fun t=>f i t*(∫u,g i u)) := (hf i).mul_const _
  have h₂ : Integrable (fun t=>∑ i,f i t*(∫u,g i u)) := integrable_finsetSum _ (fun i _ => h₁ i)
  have hh := integral_mono h₂ (hF.mul_const _) hi
  simpa only [integral_finsetSum _ (fun i _ => h₁ i),integral_mul_const] using hh

def entropyPairWeight (p : ℕ) (t : ℝ) : ℝ := ((1+t^2)⁻¹)^(p+1)

theorem entropyPairWeight_growth_le (p : ℕ) (t : ℝ) :
    entropyPairWeight p t*(1+|t|)^p ≤ (2:ℝ)^p*(1+t^2)⁻¹ := by
  have hd : 0<1+t^2 := by positivity
  have ht : 1+|t|≤2*(1+t^2) := by
    have hh : |t|^2=t^2 := sq_abs _
    nlinarith [sq_nonneg (|t|-(1/2:ℝ))]
  dsimp only [entropyPairWeight]
  calc
    _ ≤ ((1+t^2)⁻¹)^(p+1)*(2*(1+t^2))^p := by gcongr
    _ = _ := by rw [pow_succ,mul_pow]; field_simp; rw [← mul_pow]; field_simp; simp

private theorem pairFromSq {ι : Type*} [Fintype ι] (f : ι→ℝ) (U : ℝ)
    (hU : 0≤U) (hb : ∑i,(f i)^2≤U^2) : ∀i,|f i|≤U := by
  intro i
  apply (sq_le_sq₀ (abs_nonneg _) hU).mp
  rw [sq_abs]
  exact (Finset.single_le_sum (f:=fun j=>(f j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hb

/-- The single-pair entropy derivative bound with kernel exponent p+1,
together with the two collective number estimates in Lemma 6.1, implies
the joint entropy-production estimate. The constant is explicit and
independent of the finite set of all source and Kraus indices.
The two appearances of the transported number E give E, not E squared. -/
theorem entropy_pair_sum_from_number_bound (p : ℕ) {ι : Type*} [Fintype ι]
    (H C : ι→ℝ→ℝ) (δ : ι→ℝ) (U V E c : ℝ) (hU : 0≤U) (hV : 0≤V) (hE : 0≤E) (hc : 0≤c)
    (hH : ∀i,Continuous (H i)) (hC : ∀i,Continuous (C i))
    (hHN : ∀t,∑ i,(H i t)^2 ≤ (U*(1+|t|)^p)^2*E)
    (hCN : ∀t,∑ i,(C i t)^2 ≤ (V*(1+|t|)^p)^2*E)
    (hpairs : ∀i,|δ i|≤c*(∫ t, entropyPairWeight p t*H i t)*(∫ u,entropyPairWeight p u*C i u)) :
    |∑ i,δ i|≤c*((2:ℝ)^p*Real.pi)^2*U*V*E := by
  let w := entropyPairWeight p
  let q (t : ℝ) := (1+t^2)⁻¹
  let B (A : ℝ) := (2:ℝ)^p*A*Real.sqrt E
  have hw (t) : 0≤w t := by dsimp [w,entropyPairWeight]; positivity
  have hq : Integrable q := integrable_inv_one_add_sq
  have hwi : Continuous w := by
    change Continuous (fun t : ℝ => ((1+t^2)⁻¹)^(p+1)); fun_prop (disch := first | positivity | (intro x; positivity))
  have hb (A : ℝ) (ha : 0≤A) (X : ι→ℝ→ℝ) (hX : ∀t,∑i,(X i t)^2 ≤ (A*(1+|t|)^p)^2*E) (t : ℝ) :
      Real.sqrt (∑i,(X i t)^2) ≤ A*(1+|t|)^p*Real.sqrt E := by
    rw [← Real.sqrt_sq (by positivity : 0≤A*(1+|t|)^p),← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hX t)
  have hI (X : ι→ℝ→ℝ) (A : ℝ) (ha : 0≤A) (hX : ∀i,Continuous (X i))
      (hN : ∀t,∑i,(X i t)^2 ≤ (A*(1+|t|)^p)^2*E) (i : ι) :
      Integrable (fun t=>w t*X i t) := by
    apply (hq.const_mul (B A)).mono' (hwi.mul (hX i)).aestronglyMeasurable
    filter_upwards with t
    change ‖w t*X i t‖ ≤ B A*q t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw t)]
    have hsq : ∑j,(X j t)^2 ≤ (A*(1+|t|)^p*Real.sqrt E)^2 := by rw [mul_pow,Real.sq_sqrt hE]; exact hN t
    have hOne := pairFromSq (fun j=>X j t) _ (by positivity) hsq i
    calc
      _ ≤ w t*(A*(1+|t|)^p*Real.sqrt E) := mul_le_mul_of_nonneg_left hOne (hw t)
      _ = (A*Real.sqrt E)*(w t*(1+|t|)^p) := by ring
      _ ≤ (A*Real.sqrt E)*((2:ℝ)^p*q t) := mul_le_mul_of_nonneg_left (entropyPairWeight_growth_le p t) (by positivity)
      _ = _ := by dsimp only [B]; ring
  let F A t := B A*q t
  have hP (t u : ℝ) : ∑ i,(w t*H i t)*(w u*C i u) ≤ F U t*F V u := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i=>H i t) (fun i=>C i u)
    have heq (s : ℝ) (A : ℝ) (ha : 0≤A) : w s*(A*(1+|s|)^p*Real.sqrt E)≤F A s := by
      calc
        _ = (A*Real.sqrt E)*(w s*(1+|s|)^p) := by ring
        _ ≤ (A*Real.sqrt E)*((2:ℝ)^p*q s) := mul_le_mul_of_nonneg_left (entropyPairWeight_growth_le p s) (by positivity)
        _ = _ := by dsimp only [F,B]; ring
    calc
      _ = (w t*w u)*(∑i,H i t*C i u) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ (w t*w u)*(Real.sqrt (∑i,(H i t)^2)*Real.sqrt (∑i,(C i u)^2)) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg (hw t) (hw u))
      _ ≤ (w t*w u)*((U*(1+|t|)^p*Real.sqrt E)*(V*(1+|u|)^p*Real.sqrt E)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw t) (hw u))
        exact mul_le_mul (hb U hU H hHN t) (hb V hV C hCN u) (Real.sqrt_nonneg _) (by positivity)
      _ = (w t*(U*(1+|t|)^p*Real.sqrt E))*(w u*(V*(1+|u|)^p*Real.sqrt E)) := by ring
      _ ≤ _ := mul_le_mul (heq t U hU) (heq u V hV) (mul_nonneg (hw _) (by positivity)) (by dsimp [F,B,q]; positivity)
  have hAll := entropy_integrated_pair_bound _ _ (F U) (F V) (hI H U hU hH hHN) (hI C V hV hC hCN)
    (hq.const_mul _) (hq.const_mul _) hP
  have hFi (A : ℝ) : (∫t,F A t)=B A*Real.pi := by rw [show (∫t,F A t)=B A*(∫t,q t) from integral_const_mul ..,integral_univ_inv_one_add_sq]
  rw [hFi,hFi] at hAll
  calc
    _ ≤ ∑i,|δ i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑i,c*(∫t,w t*H i t)*(∫u,w u*C i u) := Finset.sum_le_sum fun i _ => hpairs i
    _ = c*(∑i,(∫t,w t*H i t)*(∫u,w u*C i u)) := by simp_rw [mul_assoc]; rw [Finset.mul_sum]
    _ ≤ c*((B U*Real.pi)*(B V*Real.pi)) := mul_le_mul_of_nonneg_left hAll hc
    _ = _ := by
      dsimp only [B]
      calc
        _ = c*((2:ℝ)^p*Real.pi)^2*U*V*(Real.sqrt E)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hE]

end TFIMCKG
