module
public import TFIMCKG.DisorderedStoppingForestBill
public import TFIMCKG.DisorderedStoppingComplexBill
public import TFIMCKG.DisorderedResamplingSupport
/-! Exact scalar absorption and real-to-complex readout. The structural
input to the end-game is explicitly the realized stopped forest and its
variation estimates; this file does not silently assume that the Gibbs
resampling procedure supplies that representation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem disorderedStoppingObservable_decay (s b k : ℕ) (hs : 0<s)
    (p t z v c : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (hq : 0<p*(b:ℝ)) (hq1 : p*(b:ℝ)<1) (ht : 1<t) (htz : t≤z)
    (hGate : t*((1-p)+p*z^b)≤z) (hv : 0≤v) (hc : 0≤c)
    (D : ℕ→ℝ)
    (hRealized : ∀ (ε : ℝ),0<ε → ∀ (r : ℕ),
      let n := r/s
      ∃ F : DisorderedGWForest b n k→ℝ,
        D r = (∑ w,disorderedGWForestWeight b n k p w*F w) ∧
        ∀ w, |F w| ≤ (1+Real.exp (v*ε*(n:ℝ))) *
          (if disorderedGWSmallLateEvent ε w then 1 else 0) +
          (1+Real.exp (c*(r:ℝ))) * (if disorderedGWLargeLateEvent ε w then 1 else 0)) :
    ∃ a C : ℝ,0<a ∧ 0≤C ∧ ∀ r,|D r|≤C*Real.exp (-a*(r:ℝ)) := by
  obtain ⟨ε,a,C,hε,ha,hC,hAbs⟩ := disorderedStopping_spatial_absorption s hs (p*(b:ℝ)) t v c k (z^k)
    hq hq1 ht hv hc (by positivity) (pow_nonneg (zero_le_one.trans (ht.le.trans htz)) _)
  refine ⟨a,C,ha,hC,fun r=>?_⟩
  obtain ⟨F,hF,hBounds⟩ := hRealized ε hε r
  rw [hF]
  exact (disorderedStoppingForest_bill b (r/s) k p t z ε
    (1+Real.exp (v*ε*((r/s:ℕ):ℝ))) (1+Real.exp (c*(r:ℝ)))
    hp hp1 ht.le htz hGate hε.le (by positivity) (by positivity) F hBounds).trans (hAbs r)

theorem disorderedStoppingObservable_decay_complex (s b k : ℕ) (hs : 0<s)
    (p t z v c : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (hq : 0<p*(b:ℝ)) (hq1 : p*(b:ℝ)<1) (ht : 1<t) (htz : t≤z)
    (hGate : t*((1-p)+p*z^b)≤z) (hv : 0≤v) (hc : 0≤c)
    (D : ℕ→ℂ)
    (hRealized : ∀ (ε : ℝ),0<ε → ∀ (r : ℕ),
      let n := r/s
      ∃ F : DisorderedGWForest b n k→ℂ,
        D r = (∑ w,(disorderedGWForestWeight b n k p w:ℂ)*F w) ∧
        ∀ w, ‖F w‖ ≤ (1+Real.exp (v*ε*(n:ℝ))) *
          (if disorderedGWSmallLateEvent ε w then 1 else 0) +
          (1+Real.exp (c*(r:ℝ))) * (if disorderedGWLargeLateEvent ε w then 1 else 0)) :
    ∃ a C : ℝ,0<a ∧ 0≤C ∧ ∀ r,‖D r‖≤C*Real.exp (-a*(r:ℝ)) := by
  obtain ⟨ε,a,C,hε,ha,hC,hAbs⟩ := disorderedStopping_spatial_absorption s hs (p*(b:ℝ)) t v c k (z^k)
    hq hq1 ht hv hc (by positivity) (pow_nonneg (zero_le_one.trans (ht.le.trans htz)) _)
  refine ⟨a,C,ha,hC,fun r=>?_⟩
  obtain ⟨F,hF,hBounds⟩ := hRealized ε hε r
  rw [hF]
  exact (disorderedStoppingForest_complex_bill b (r/s) k p t z ε
    (1+Real.exp (v*ε*((r/s:ℕ):ℝ))) (1+Real.exp (c*(r:ℝ)))
    hp hp1 ht.le htz hGate hε.le (by positivity) (by positivity) F hBounds).trans (hAbs r)

theorem disorderedComplexReadout_of_real {Ω : Type*}
    (E : (Ω→ℂ) →ₗ[ℂ] ℂ) (C : ℝ)
    (hReal : ∀ f : Ω→ℝ,(∀ x,|f x|≤1) → ‖E (fun x=>(f x:ℂ))‖≤C)
    (F : Ω→ℂ) (hF : ∀ x,‖F x‖≤1) :
    ‖E F‖≤2*C := by
  let R (x : Ω) := (F x).re
  let I (x : Ω) := (F x).im
  have hEq : F = (fun x=>(R x:ℂ)) + Complex.I • (fun x=>(I x:ℂ)) := by
    funext x
    change F x = (R x:ℂ)+Complex.I*(I x:ℂ)
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (F x)).symm
  have hR : ∀ x, |R x|≤1 := fun x=>(Complex.abs_re_le_norm _).trans (hF x)
  have hI : ∀ x, |I x|≤1 := fun x=>(Complex.abs_im_le_norm _).trans (hF x)
  rw [hEq,map_add,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  exact (add_le_add (hReal R hR) (hReal I hI)).trans_eq (by ring)

end TFIMCKG
