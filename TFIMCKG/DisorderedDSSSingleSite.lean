module
public import TFIMCKG.DisorderedIsingBoundaryResponse
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exact finite reduction of the covariance estimate used by the
disordered static proof to the single-site instance of DSS Theorem 1.1.
All arbitrary signed background fields remain in the normalization. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def disorderedDSSFieldToggle (h : V→ℝ) (y : V) (t : ℝ) (z : V) : ℝ :=
  h z+if z=y then t else 0

def disorderedDSSMagnetization (src dst : E→V) (J : E→ℝ)
    (h : V→ℝ) (x y : V) (t : ℝ) : ℝ :=
  disorderedIsingMean src dst J (disorderedDSSFieldToggle h y t) (fun s=>spin (s x))

/-- DSS Theorem 1.1 restricted to a genuine single-site positive increment
of an arbitrary signed real background field. -/
def DisorderedDSSSingleSiteInput (src dst : E→V) (J : E→ℝ) : Prop :=
  ∀ (h : V→ℝ) (x y : V) (t : ℝ),0<t →
    disorderedDSSMagnetization src dst J h x y t-
      disorderedDSSMagnetization src dst J h x y (-t)≤
    disorderedDSSMagnetization src dst J (fun _=>0) x y t-
      disorderedDSSMagnetization src dst J (fun _=>0) x y (-t)

private theorem disorderedDSSWeight_toggle (src dst : E→V) (J : E→ℝ)
    (h : V→ℝ) (y : V) (t : ℝ) (s : SpinConfig V) :
    disorderedIsingWeight src dst J (disorderedDSSFieldToggle h y t) s=
      disorderedIsingWeight src dst J h s*Real.exp (t*spin (s y)) := by
  have hs : (∑ z : V,disorderedDSSFieldToggle h y t z*spin (s z))=
      (∑ z : V,h z*spin (s z))+t*spin (s y) := by
    simp only [disorderedDSSFieldToggle,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
    congr 1
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy
      simp [hzy]
    · simp
  unfold disorderedIsingWeight
  rw [hs,Real.exp_add,mul_assoc]

theorem disorderedDSSMagnetization_hasDerivAt (src dst : E→V) (J : E→ℝ)
    (h : V→ℝ) (x y : V) :
    HasDerivAt (disorderedDSSMagnetization src dst J h x y)
      (disorderedIsingSpinCov src dst J h x y) 0 := by
  let W := disorderedIsingWeight src dst J h
  let q := disorderedSpinNormalized W
  let F (s : SpinConfig V) := spin (s x)
  let G (s : SpinConfig V) := spin (s y)
  let Z := ∑ s,W s
  have hZ : 0<Z := disorderedSpinNormalized_den_pos W (disorderedIsingWeight_pos src dst J h)
  have hq : disorderedFiniteLaw q :=
    disorderedSpinNormalized_law W (disorderedIsingWeight_pos src dst J h)
  have hM : disorderedDSSMagnetization src dst J h x y=disorderedFiniteFieldMean q G F := by
    funext t
    unfold disorderedDSSMagnetization disorderedIsingMean disorderedLawMean
    unfold disorderedSpinNormalized disorderedFiniteFieldMean q
    simp_rw [disorderedDSSWeight_toggle]
    change (∑ s,(W s*Real.exp (t*G s)/(∑ r,W r*Real.exp (t*G r)))*F s)=
      (∑ s,W s/Z*Real.exp (t*G s)*F s)/(∑ r,W r/Z*Real.exp (t*G r))
    have h₁ (s : SpinConfig V) :
        W s/Z*Real.exp (t*G s)=(W s*Real.exp (t*G s))/Z := by ring
    simp_rw [h₁,div_mul_eq_mul_div,←Finset.sum_div]
    rw [div_div_div_cancel_right₀ hZ.ne']
  have hAt (U : SpinConfig V→ℝ) :
      disorderedFiniteFieldMean q G U 0=disorderedLawMean q U := by
    simp [disorderedFiniteFieldMean,disorderedLawMean,hq.2]
  rw [hM]
  have hd := disorderedFiniteFieldMean_hasDerivAt q G F hq.1 hq.2 0
  simpa only [disorderedFiniteFieldCov,hAt,disorderedIsingSpinCov,disorderedLawCov,q,W,F,G] using hd

private theorem disorderedDSS_zero_onePoint (src dst : E→V) (J : E→ℝ) (x : V) :
    disorderedIsingMean src dst J (fun _=>0) (fun s=>spin (s x))=0 := by
  let f : SpinConfig V ≃ SpinConfig V := {
    toFun := fun s y => !(s y)
    invFun := fun s y => !(s y)
    left_inv := by intro s; funext y; simp
    right_inv := by intro s; funext y; simp }
  let W := disorderedIsingWeight src dst J (fun _=>0)
  have hf (s : SpinConfig V) : W (f s)=W s := by
    unfold W disorderedIsingWeight fkSpinWeight
    simp only [zero_mul,Finset.sum_const_zero,Real.exp_zero,mul_one]
    apply Finset.prod_congr rfl
    intro e _
    congr 1
    change J e*spin (!(s (src e)))*spin (!(s (dst e)))=_
    simp only [spin_not]
    ring
  let q := disorderedSpinNormalized W
  let n := disorderedLawMean q (fun s=>spin (s x))
  have e := f.sum_comp (fun s=>q s*spin (s x))
  have hw (s : SpinConfig V) : q (f s)=q s := by simp only [q,disorderedSpinNormalized,hf]
  have hspin (s : SpinConfig V) : spin (f s x)=-spin (s x) := spin_not _
  change (∑ s,q (f s)*spin (f s x))=n at e
  simp only [hw,hspin,mul_neg,Finset.sum_neg_distrib] at e
  change -n=n at e
  change n=0
  linarith [e]

theorem disorderedDSS_covariance_of_single_site (src dst : E→V) (J : E→ℝ)
    (hDSS : DisorderedDSSSingleSiteInput src dst J) : DisorderedDSSInput src dst J := by
  intro h x y
  let m (h : V→ℝ) := disorderedDSSMagnetization src dst J h x y
  let d (h : V→ℝ) := disorderedIsingSpinCov src dst J h x y
  let z : V→ℝ := fun _=>0
  have hD (h : V→ℝ) : HasDerivAt (fun t=>m h t-m h (-t)) (2*d h) 0 := by
    have hp : HasDerivAt (m h) (d h) 0 := disorderedDSSMagnetization_hasDerivAt src dst J h x y
    have hn : HasDerivAt (fun t=>m h (-t)) (-d h) 0 := by
      have he : HasDerivAt (m h) (d h) (-(0:ℝ)) := by simpa only [neg_zero] using hp
      simpa only [Function.comp_def,mul_neg, mul_one] using he.comp 0 (hasDerivAt_id (0:ℝ)).neg
    convert hp.sub hn using 1
    ring
  have hL (h : V→ℝ) :
      Tendsto (fun t : ℝ=>t⁻¹*(m h t-m h (-t))) (𝓝[>] (0:ℝ)) (𝓝 (2*d h)) := by
    simpa only [zero_add,neg_zero,sub_self,sub_zero,smul_eq_mul] using (hD h).tendsto_slope_zero_right
  have hcmp := le_of_tendsto_of_tendsto (hL h) (hL z) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    exact mul_le_mul_of_nonneg_left (hDSS h x y t ht') (inv_nonneg.mpr ht'.le))
  have hz : d z=disorderedIsingZeroTwoPoint src dst J x y := by
    change disorderedIsingZeroTwoPoint src dst J x y-
      disorderedIsingMean src dst J z (fun s=>spin (s x))*
        disorderedIsingMean src dst J z (fun s=>spin (s y))=_
    rw [disorderedDSS_zero_onePoint src dst J x,zero_mul,sub_zero]
  rw [hz] at hcmp
  change d h≤disorderedIsingZeroTwoPoint src dst J x y
  linarith only [hcmp]

end TFIMCKG
