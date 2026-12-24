module
public import TFIMCKG.DisorderedIsingPinned
public import TFIMCKG.DisorderedPathFieldInfluence
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Actual finite pinned Ising boundary interpolation with precisely
the cited DSS upper bound and a separate BG spatial two-point envelope.
The response pays physical boundary bonds one by one. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {Ω : Type*} [Fintype Ω]

def disorderedLawMean (q F : Ω→ℝ) : ℝ := ∑ s,q s*F s

def disorderedLawCov (q F G : Ω→ℝ) : ℝ :=
  disorderedLawMean q (fun s=>F s*G s)-disorderedLawMean q F*disorderedLawMean q G

theorem disorderedLawCov_linear {I : Type*} [Fintype I] (q F : Ω→ℝ)
    (G : I→Ω→ℝ) (w : I→ℝ) :
    disorderedLawCov q F (fun s=>∑ i,w i*G i s)=
      ∑ i,w i*disorderedLawCov q F (G i) := by
  have hM (H : Ω→ℝ) :
      disorderedLawMean q (fun s=>H s*(∑ i,w i*G i s)) =
        ∑ i,w i*disorderedLawMean q (fun s=>H s*G i s) := by
    unfold disorderedLawMean
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hOne : disorderedLawMean q (fun s=>∑ i,w i*G i s)=∑ i,w i*disorderedLawMean q (G i) := by
    simpa only [one_mul] using hM (fun _=>1)
  unfold disorderedLawCov
  rw [hM,hOne,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem disorderedFiniteFieldMean_as_law (q u F : Ω→ℝ) (θ : ℝ) :
    disorderedFiniteFieldMean q u F θ = disorderedLawMean (fun s=>
      q s*Real.exp (θ*u s)/(∑ r,q r*Real.exp (θ*u r))) F := by
  unfold disorderedFiniteFieldMean disorderedLawMean
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem disorderedFiniteFieldCov_linear {I : Type*} [Fintype I] (q u F : Ω→ℝ)
    (G : I→Ω→ℝ) (w : I→ℝ) (θ : ℝ) :
    disorderedFiniteFieldCov q u F (fun s=>∑ i,w i*G i s) θ=
      ∑ i,w i*disorderedFiniteFieldCov q u F (G i) θ := by
  unfold disorderedFiniteFieldCov
  simp_rw [disorderedFiniteFieldMean_as_law]
  exact disorderedLawCov_linear _ _ _ _

theorem disorderedFiniteFieldMean_boundary_one_sided (q u F : Ω→ℝ)
    (hq : disorderedFiniteLaw q) (C : ℝ)
    (hCov : ∀ θ∈Set.Icc (-1:ℝ) 1, disorderedFiniteFieldCov q u F u θ≤C) :
    disorderedFiniteFieldMean q u F 1-disorderedFiniteFieldMean q u F (-1)≤2*C := by
  let G := fun θ : ℝ=>θ*C-disorderedFiniteFieldMean q u F θ
  have hD (θ : ℝ) :
      HasDerivAt G (C-disorderedFiniteFieldCov q u F u θ) θ := by
    have hθ : HasDerivAt (fun t : ℝ=>t*C) C θ := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id θ).mul_const C
    exact hθ.sub (disorderedFiniteFieldMean_hasDerivAt q u F hq.1 hq.2 θ)
  have hMono : MonotoneOn G (Set.Icc (-1:ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun θ _=>(hD θ).continuousAt.continuousWithinAt)
      (fun θ _=>(hD θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ=>by rw [(hD θ).deriv]; exact sub_nonneg.mpr (hCov θ (interior_subset hθ)))
  have hh := hMono (Set.left_mem_Icc.mpr (by norm_num))
    (Set.right_mem_Icc.mpr (by norm_num)) (show (-1:ℝ)≤1 by norm_num)
  dsimp [G] at hh
  linarith only [hh]

section Ising
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]

def disorderedIsingMean (src dst : E→V) (J : E→ℝ) (h : V→ℝ) (F : SpinConfig V→ℝ) : ℝ :=
  disorderedLawMean (disorderedSpinNormalized (disorderedIsingWeight src dst J h)) F

def disorderedIsingSpinCov (src dst : E→V) (J : E→ℝ) (h : V→ℝ) (x y : V) : ℝ :=
  disorderedLawCov (disorderedSpinNormalized (disorderedIsingWeight src dst J h))
    (fun s=>spin (s x)) (fun s=>spin (s y))

def disorderedIsingZeroTwoPoint (src dst : E→V) (J : E→ℝ) (x y : V) : ℝ :=
  disorderedIsingMean src dst J (fun _=>0) (fun s=>spin (s x)*spin (s y))

/-- Original DSS finite-graph input at precisely the scope required:
arbitrary signs and strengths of the inhomogeneous longitudinal field. -/
def DisorderedDSSInput (src dst : E→V) (J : E→ℝ) : Prop :=
  ∀ (h : V→ℝ) (x y : V), disorderedIsingSpinCov src dst J h x y≤disorderedIsingZeroTwoPoint src dst J x y

/-- Each label is an actual collar bond and carries its own coupling.
At a time-mesh with spacing Δt this coefficient is J·Δt. -/
def disorderedCrossingField (x : I→V) (w : I→ℝ) (θ : ℝ) (h : V→ℝ) (v : V) : ℝ :=
  h v+θ*(∑ i, if x i=v then w i else 0)

private theorem disorderedCrossingField_weight (src dst : E→V) (J : E→ℝ) (h : V→ℝ)
    (x : I→V) (w : I→ℝ) (θ : ℝ) (s : SpinConfig V) :
    disorderedIsingWeight src dst J (disorderedCrossingField x w θ h) s =
      disorderedIsingWeight src dst J h s*Real.exp (θ*∑ i,w i*spin (s (x i))) := by
  have H : (∑ v,disorderedCrossingField x w θ h v*spin (s v)) =
    (∑ v,h v*spin (s v))+θ*(∑ i,w i*spin (s (x i))) := by
    unfold disorderedCrossingField
    simp_rw [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    congr 1
    apply congrArg (θ*·)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  unfold disorderedIsingWeight
  rw [H,Real.exp_add]
  ring

private theorem disorderedCrossingField_normalized (src dst : E→V) (J : E→ℝ) (h : V→ℝ)
    (x : I→V) (w : I→ℝ) (θ : ℝ) (s : SpinConfig V) :
    let q := disorderedSpinNormalized (disorderedIsingWeight src dst J h)
    let u := fun s : SpinConfig V=>∑ i,w i*spin (s (x i))
    disorderedSpinNormalized (disorderedIsingWeight src dst J (disorderedCrossingField x w θ h)) s =
      q s*Real.exp (θ*u s)/(∑ r,q r*Real.exp (θ*u r)) := by
  intro q u
  let A := disorderedIsingWeight src dst J h
  let Z := ∑ r,A r
  have hZ : 0<Z := disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos src dst J h)
  unfold disorderedSpinNormalized q
  simp_rw [disorderedCrossingField_weight src dst J h x w θ]
  change A s*Real.exp (θ*u s)/(∑ r,A r*Real.exp (θ*u r))=
    (A s/Z)*Real.exp (θ*u s)/(∑ r,(A r/Z)*Real.exp (θ*u r))
  have he (r : SpinConfig V) : A r/Z*Real.exp (θ*u r)=(A r*Real.exp (θ*u r))/Z := by ring
  simp_rw [he,←Finset.sum_div]
  rw [div_div_div_cancel_right₀ hZ.ne']

theorem disorderedIsingBoundaryResponse_of_DSS (src dst : E→V) (J : E→ℝ)
    (h : V→ℝ) (x : I→V) (w : I→ℝ) (hw : ∀ i,0≤w i)
    (hDSS : DisorderedDSSInput src dst J) (o : V) (B : I→ℝ)
    (hBG : ∀ i,disorderedIsingZeroTwoPoint src dst J o (x i)≤B i) :
    disorderedIsingMean src dst J (disorderedCrossingField x w 1 h) (fun s=>spin (s o))-
      disorderedIsingMean src dst J (disorderedCrossingField x w (-1) h) (fun s=>spin (s o)) ≤
      2*∑ i,w i*B i := by
  let q := disorderedSpinNormalized (disorderedIsingWeight src dst J h)
  let u := fun s : SpinConfig V=>∑ i,w i*spin (s (x i))
  let F := fun s : SpinConfig V=>spin (s o)
  have hq : disorderedFiniteLaw q :=
    disorderedSpinNormalized_law _ (disorderedIsingWeight_pos src dst J h)
  have hEq (θ : ℝ) : disorderedIsingMean src dst J (disorderedCrossingField x w θ h) F =
      disorderedFiniteFieldMean q u F θ := by
    unfold disorderedIsingMean
    rw [disorderedFiniteFieldMean_as_law]
    congr 1
    funext s
    exact disorderedCrossingField_normalized src dst J h x w θ s
  rw [hEq 1,hEq (-1)]
  apply disorderedFiniteFieldMean_boundary_one_sided q u F hq
  intro θ _
  change disorderedFiniteFieldCov q u F (fun s=>∑ i,w i*spin (s (x i))) θ≤_
  rw [disorderedFiniteFieldCov_linear]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have hC : disorderedFiniteFieldCov q u F (fun s=>spin (s (x i))) θ =
      disorderedIsingSpinCov src dst J (disorderedCrossingField x w θ h) o (x i) := by
    unfold disorderedFiniteFieldCov disorderedIsingSpinCov
    simp_rw [disorderedFiniteFieldMean_as_law]
    have hL : (fun s=>q s*Real.exp (θ*u s)/(∑ r,q r*Real.exp (θ*u r))) =
        disorderedSpinNormalized (disorderedIsingWeight src dst J (disorderedCrossingField x w θ h)) := by
      funext s
      exact (disorderedCrossingField_normalized src dst J h x w θ s).symm
    rw [hL]
    rfl
  rw [hC]
  exact (hDSS _ o (x i)).trans (hBG i)

end Ising
end TFIMCKG
