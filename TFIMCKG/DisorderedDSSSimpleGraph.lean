module
public import TFIMCKG.DisorderedDSSSingleSite
public import TFIMCKG.DisorderedSafeSiteStaticInput

/-! The standard simple-graph DSS single-site theorem, expressed as a
symmetric, zero-diagonal nonnegative coupling matrix. Coalescing labels
does not change the original normalized signed finite Ising law. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def disorderedDSSCoalescedCoupling (src dst : E→V) (J : E→ℝ) (x y : V) : ℝ :=
  ∑ e,if src e=dst e then 0 else
    ((if x=src e then if y=dst e then J e else 0 else 0)+
     (if x=dst e then if y=src e then J e else 0 else 0))

def disorderedDSSLoopConstant (src dst : E→V) (J : E→ℝ) : ℝ :=
  ∑ e,if src e=dst e then J e else 0

omit [Fintype V] in
theorem disorderedDSSCoalescedCoupling_symm (src dst : E→V) (J : E→ℝ) :
    ∀ x y,disorderedDSSCoalescedCoupling src dst J x y=disorderedDSSCoalescedCoupling src dst J y x := by
  intro x y
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : src e=dst e
  · simp [h]
  · simp only [h,ite_false]
    by_cases h₁ : x=src e <;> by_cases h₂ : y=dst e <;>
      by_cases h₃ : x=dst e <;> by_cases h₄ : y=src e <;> simp [h₁,h₂,h₃,h₄,h,Ne.symm h,add_comm]

omit [Fintype V] in
theorem disorderedDSSCoalescedCoupling_diagonal (src dst : E→V) (J : E→ℝ) (x : V) :
    disorderedDSSCoalescedCoupling src dst J x x=0 := by
  apply Finset.sum_eq_zero
  intro e _
  by_cases h : src e=dst e
  · simp [h]
  · by_cases hx : x=src e <;> by_cases hy : x=dst e
    · exact (h (hx.symm.trans hy)).elim
    all_goals simp [h,Ne.symm h,hx,hy]

omit [Fintype V] in
theorem disorderedDSSCoalescedCoupling_nonneg (src dst : E→V) (J : E→ℝ)
    (hJ : ∀ e,0≤J e) (x y : V) : 0≤disorderedDSSCoalescedCoupling src dst J x y := by
  apply Finset.sum_nonneg
  intro e _
  by_cases h : src e=dst e
  · simp [h]
  · simp only [h,ite_false]
    apply add_nonneg <;> exact ite_nonneg (ite_nonneg (hJ e) le_rfl) le_rfl

/-- Half of the sum over ordered pairs counts each actual unordered
interaction once. Diagonal entries of A are zero. -/
def disorderedDSSMatrixWeight (A : V→V→ℝ) (h : V→ℝ) (s : SpinConfig V) : ℝ :=
  Real.exp ((1/2)*(∑ x : V,∑ y : V,A x y*spin (s x)*spin (s y))+
    ∑ x : V,h x*spin (s x))

def disorderedDSSMatrixMagnetization (A : V→V→ℝ) (h : V→ℝ)
    (x y : V) (t : ℝ) : ℝ :=
  disorderedLawMean (disorderedSpinNormalized
    (disorderedDSSMatrixWeight A (disorderedDSSFieldToggle h y t))) (fun s=>spin (s x))

/-- The ordinary finite simple ferromagnetic Ising single-site case
of Ding–Song–Sun Theorem 1.1. Non-edges are the zero coefficients. -/
def DisorderedStandardFiniteDSSSingleSite : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V→V→ℝ), (∀ x y,A x y=A y x) → (∀ x,A x x=0) → (∀ x y,0≤A x y) →
    ∀ (h : V→ℝ) (x y : V) (t : ℝ),0<t →
    disorderedDSSMatrixMagnetization A h x y t-
      disorderedDSSMatrixMagnetization A h x y (-t)≤
    disorderedDSSMatrixMagnetization A (fun _=>0) x y t-
      disorderedDSSMatrixMagnetization A (fun _=>0) x y (-t)

private theorem disorderedDSSEdgeEnergy (f : V→ℝ) (u v : V) (j : ℝ) :
    (∑ x : V,∑ y : V,(if x=u then if y=v then j else 0 else 0)*f x*f y)=
      j*f u*f v := by
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  · intro x _ hx
    simp [hx]
  · simp

private theorem disorderedDSSCoalesced_energy (src dst : E→V) (J : E→ℝ)
    (s : SpinConfig V) :
    (∑ e,J e*spin (s (src e))*spin (s (dst e))) =
      disorderedDSSLoopConstant src dst J +
        (1/2)*(∑ x : V,∑ y : V,disorderedDSSCoalescedCoupling src dst J x y*spin (s x)*spin (s y)) := by
  let f (v : V) := spin (s v)
  let p (e : E) (x y : V) := (if x=src e then if y=dst e then J e else 0 else 0)
  let q (e : E) (x y : V) := (if x=dst e then if y=src e then J e else 0 else 0)
  let w (e : E) (x y : V) := if src e=dst e then 0 else p e x y+q e x y
  have he (x y : V) : disorderedDSSCoalescedCoupling src dst J x y=∑ e,w e x y := rfl
  have hsum (e : E) : (∑ x : V,∑ y : V,w e x y*f x*f y)=
      if src e=dst e then 0 else 2*(J e*f (src e)*f (dst e)) := by
    by_cases he : src e=dst e
    · simp [w,he]
    · simp only [w,he,ite_false,add_mul,Finset.sum_add_distrib]
      unfold p q
      rw [disorderedDSSEdgeEnergy,disorderedDSSEdgeEnergy]
      ring
  have hswap :
      (∑ x : V,∑ y : V,disorderedDSSCoalescedCoupling src dst J x y*f x*f y)=
        ∑ e,∑ x : V,∑ y : V,w e x y*f x*f y := by
    simp_rw [he,Finset.sum_mul]
    calc
      _ = ∑ x : V,∑ e,∑ y : V,w e x y*f x*f y := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  change (∑ e,J e*f (src e)*f (dst e))=
    disorderedDSSLoopConstant src dst J+
      (1/2)*(∑ x : V,∑ y : V,disorderedDSSCoalescedCoupling src dst J x y*f x*f y)
  rw [hswap]
  simp_rw [hsum]
  unfold disorderedDSSLoopConstant
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : src e=dst e
  · rw [ite_eq_left h,ite_eq_left h,h]
    cases b : s (dst e) <;> norm_num [f,b,spin]
  · rw [ite_eq_right h,ite_eq_right h]
    ring

theorem disorderedDSS_coalesced_weight (src dst : E→V) (J : E→ℝ)
    (h : V→ℝ) (s : SpinConfig V) :
    disorderedIsingWeight src dst J h s=
      Real.exp (disorderedDSSLoopConstant src dst J) *
      disorderedDSSMatrixWeight (disorderedDSSCoalescedCoupling src dst J) h s := by
  unfold disorderedIsingWeight fkSpinWeight disorderedDSSMatrixWeight
  rw [←Real.exp_sum,←Real.exp_add,disorderedDSSCoalesced_energy,add_assoc,Real.exp_add]

theorem disorderedDSS_coalesced_normalized (src dst : E→V) (J : E→ℝ)
    (h : V→ℝ) (s : SpinConfig V) :
    disorderedSpinNormalized (disorderedIsingWeight src dst J h) s=
      disorderedSpinNormalized
        (disorderedDSSMatrixWeight (disorderedDSSCoalescedCoupling src dst J) h) s := by
  unfold disorderedSpinNormalized
  simp_rw [disorderedDSS_coalesced_weight,←Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

theorem disorderedDSS_coalesced_all_means_cov (src dst : E→V) (J : E→ℝ)
    (h : V→ℝ) (F G : SpinConfig V→ℝ) :
    let q := disorderedSpinNormalized
      (disorderedDSSMatrixWeight (disorderedDSSCoalescedCoupling src dst J) h)
    disorderedIsingMean src dst J h F=disorderedLawMean q F ∧
      disorderedLawCov (disorderedSpinNormalized (disorderedIsingWeight src dst J h)) F G=
        disorderedLawCov q F G := by
  intro q
  have he : disorderedSpinNormalized (disorderedIsingWeight src dst J h)=q :=
    funext (disorderedDSS_coalesced_normalized src dst J h)
  exact ⟨by rw [disorderedIsingMean,he], by rw [he]⟩

theorem disorderedFiniteDSS_of_standard_single_site
    (h : DisorderedStandardFiniteDSSSingleSite) : DisorderedFiniteDSS := by
  intro V E _ _ _ _ src dst J hJ
  apply disorderedDSS_covariance_of_single_site src dst J
  intro f x y t ht
  have he (g : V→ℝ) (u : ℝ) :
      disorderedDSSMagnetization src dst J g x y u=
        disorderedDSSMatrixMagnetization (disorderedDSSCoalescedCoupling src dst J) g x y u :=
    (disorderedDSS_coalesced_all_means_cov src dst J
      (disorderedDSSFieldToggle g y u) (fun s=>spin (s x)) (fun s=>spin (s y))).1
  simp_rw [he]
  exact h V (disorderedDSSCoalescedCoupling src dst J)
    (disorderedDSSCoalescedCoupling_symm src dst J)
    (disorderedDSSCoalescedCoupling_diagonal src dst J)
    (disorderedDSSCoalescedCoupling_nonneg src dst J hJ) f x y t ht

end TFIMCKG
