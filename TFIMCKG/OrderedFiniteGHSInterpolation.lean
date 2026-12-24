module
public import TFIMCKG.DisorderedPinnedGridInfluence
import all TFIMCKG.DisorderedIsingBoundaryResponse

/-! Universal GHS in its usual third-truncated-spin-correlation form,
and its finite-volume consequence for a common positive boundary increment.
No TFIM, ghost fields, line comparisons, or asymptotics enter the premise. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped BigOperators Classical

def orderedLawThird {Ω : Type*} [Fintype Ω] (q F G H : Ω→ℝ) : ℝ :=
  disorderedLawMean q (fun a=>F a*G a*H a)
    -disorderedLawMean q (fun a=>F a*G a)*disorderedLawMean q H
    -disorderedLawMean q (fun a=>F a*H a)*disorderedLawMean q G
    -disorderedLawMean q (fun a=>G a*H a)*disorderedLawMean q F
    +2*disorderedLawMean q F*disorderedLawMean q G*disorderedLawMean q H

/-- The standard finite GHS inequality for nonnegative bond strengths and
nonnegative site fields. Parallel bonds are labels and can be summed;
loops only contribute a common scalar to numerator and partition sum. -/
def OrderedFiniteFerromagneticIsingGHS : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E→V) (J : E→ℝ) (h : V→ℝ),
    (∀ e,0≤J e) → (∀ x,0≤h x) → ∀ x y z : V,
    orderedLawThird (disorderedSpinNormalized (disorderedIsingWeight src dst J h))
      (fun σ=>spin (σ x)) (fun σ=>spin (σ y)) (fun σ=>spin (σ z))≤0

section Ising
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

private def orderedIsingSlope (d : V→ℝ) (σ : SpinConfig V) : ℝ :=
  ∑ z,d z*spin (σ z)

private theorem orderedIsingAffineLaw (src dst : E→V) (J : E→ℝ)
    (h d : V→ℝ) (t : ℝ) :
    let q := disorderedSpinNormalized (disorderedIsingWeight src dst J h)
    let u := orderedIsingSlope d
    disorderedSpinNormalized (disorderedIsingWeight src dst J (fun z=>h z+t*d z)) =
      fun σ=>q σ*Real.exp (t*u σ)/(∑ a,q a*Real.exp (t*u a)) := by
  intro q u
  have he : disorderedCrossingField id d t h=(fun z=>h z+t*d z) := by
    funext z
    unfold disorderedCrossingField
    simp only [id_eq]
    congr 2
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hw
      simp [hw]
    · simp
  rw [←he]
  funext σ
  exact disorderedCrossingField_normalized src dst J h id d t σ

private theorem orderedIsingAffineMean (src dst : E→V) (J : E→ℝ)
    (h d : V→ℝ) (F : SpinConfig V→ℝ) :
    (fun t=>disorderedIsingMean src dst J (fun z=>h z+t*d z) F) =
      disorderedFiniteFieldMean (disorderedSpinNormalized (disorderedIsingWeight src dst J h))
        (orderedIsingSlope d) F := by
  funext t
  unfold disorderedIsingMean
  rw [disorderedFiniteFieldMean_as_law]
  exact congrArg (fun q=>disorderedLawMean q F) (orderedIsingAffineLaw src dst J h d t)

theorem ordered_ising_affine_spin_mean_derivative (src dst : E→V) (J : E→ℝ)
    (h d : V→ℝ) (x : V) (t : ℝ) :
    HasDerivAt (fun t=>disorderedIsingMean src dst J (fun z=>h z+t*d z) (fun σ=>spin (σ x)))
      (∑ z,d z*disorderedIsingSpinCov src dst J (fun z=>h z+t*d z) x z) t := by
  let q := disorderedSpinNormalized (disorderedIsingWeight src dst J h)
  let u := orderedIsingSlope d
  let F := fun σ : SpinConfig V=>spin (σ x)
  have hq := disorderedSpinNormalized_law _ (disorderedIsingWeight_pos src dst J h)
  have hd := disorderedFiniteFieldMean_hasDerivAt q u F hq.1 hq.2 t
  rw [orderedIsingAffineMean]
  have hd' : disorderedFiniteFieldCov q u F u t =
      ∑ z,d z*disorderedIsingSpinCov src dst J (fun z=>h z+t*d z) x z := by
    change disorderedFiniteFieldCov q u F (fun σ=>∑ z,d z*spin (σ z)) t = _
    rw [disorderedFiniteFieldCov_linear]
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    unfold disorderedFiniteFieldCov disorderedIsingSpinCov
    simp_rw [disorderedFiniteFieldMean_as_law]
    have hlaw : (fun σ=>q σ*Real.exp (t*u σ)/(∑ a,q a*Real.exp (t*u a)))=
        disorderedSpinNormalized (disorderedIsingWeight src dst J (fun z=>h z+t*d z)) :=
      (orderedIsingAffineLaw src dst J h d t).symm
    rw [hlaw]
    rfl
  rwa [hd'] at hd

theorem ordered_ising_affine_spin_cov_derivative (src dst : E→V) (J : E→ℝ)
    (h d : V→ℝ) (x y : V) (t : ℝ) :
    let p := disorderedSpinNormalized (disorderedIsingWeight src dst J (fun z=>h z+t*d z))
    HasDerivAt (fun t=>disorderedIsingSpinCov src dst J (fun z=>h z+t*d z) x y)
      (∑ z,d z*orderedLawThird p (fun σ=>spin (σ x)) (fun σ=>spin (σ y)) (fun σ=>spin (σ z))) t := by
  intro p
  let q := disorderedSpinNormalized (disorderedIsingWeight src dst J h)
  let u := orderedIsingSlope d
  let F := fun σ : SpinConfig V=>spin (σ x)
  let G := fun σ : SpinConfig V=>spin (σ y)
  let M := disorderedFiniteFieldMean q u
  let C := fun A B=>disorderedFiniteFieldCov q u A B t
  let S := fun z : V => fun σ : SpinConfig V=>spin (σ z)
  have hq : disorderedFiniteLaw q := disorderedSpinNormalized_law _ (disorderedIsingWeight_pos src dst J h)
  have hD (A : SpinConfig V→ℝ) := disorderedFiniteFieldMean_hasDerivAt q u A hq.1 hq.2 t
  have hh := (hD (fun σ=>F σ*G σ)).sub ((hD F).mul (hD G))
  have hFunc : (fun t=>disorderedIsingSpinCov src dst J (fun z=>h z+t*d z) x y)=
      (fun t=>M (fun σ=>F σ*G σ) t-M F t*M G t) := by
    funext v
    have hm (A : SpinConfig V→ℝ) :
        disorderedIsingMean src dst J (fun z=>h z+v*d z) A=M A v :=
      congrFun (orderedIsingAffineMean src dst J h d A) v
    change disorderedIsingMean src dst J (fun z=>h z+v*d z) (fun σ=>F σ*G σ) -
      disorderedIsingMean src dst J (fun z=>h z+v*d z) F *
        disorderedIsingMean src dst J (fun z=>h z+v*d z) G = _
    rw [hm,hm,hm]
  have hM (A : SpinConfig V→ℝ) : M A t=disorderedLawMean p A := by
    unfold M
    rw [disorderedFiniteFieldMean_as_law]
    exact congrArg (fun r=>disorderedLawMean r A) (orderedIsingAffineLaw src dst J h d t).symm
  have hC (A : SpinConfig V→ℝ) : C A u=∑ z,d z*C A (S z) :=
    disorderedFiniteFieldCov_linear q u A S d t
  have hη (A B : SpinConfig V→ℝ) :
      C A B=disorderedLawMean p (fun σ=>A σ*B σ)-disorderedLawMean p A*disorderedLawMean p B := by
    change M (fun σ=>A σ*B σ) t-M A t*M B t=_
    simp only [hM]
  have hChange : C (fun σ=>F σ*G σ) u-(C F u * M G t+M F t*C G u) =
      ∑ z,d z*orderedLawThird p F G (S z) := by
    rw [hC,hC,hC,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    simp only [hη,hM,orderedLawThird]
    ring
  rw [hFunc]
  have h' : HasDerivAt (fun t=>M (fun σ=>F σ*G σ) t-M F t*M G t)
      (C (fun σ=>F σ*G σ) u-(C F u*M G t+M F t*C G u)) t := hh
  rwa [hChange] at h'

theorem ordered_ising_spin_cov_antitone_of_GHS (hGHS : OrderedFiniteFerromagneticIsingGHS)
    (src dst : E→V) (J : E→ℝ) (h d : V→ℝ) (hJ : ∀e,0≤J e)
    (hh : ∀z,0≤h z) (hd : ∀z,0≤d z) (x y : V) :
    disorderedIsingSpinCov src dst J (fun z=>h z+d z) x y ≤
      disorderedIsingSpinCov src dst J h x y := by
  let f t := disorderedIsingSpinCov src dst J (fun z=>h z+t*d z) x y
  have hDer t := ordered_ising_affine_spin_cov_derivative src dst J h d x y t
  have hAnti : AntitoneOn f (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _=>(hDer t).continuousAt.continuousWithinAt)
      (fun t _=>(hDer t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    rw [(hDer t).deriv]
    apply Finset.sum_nonpos
    intro z _
    exact mul_nonpos_of_nonneg_of_nonpos (hd z) (hGHS src dst J _ hJ
      (fun w=>add_nonneg (hh w) (mul_nonneg ht' (hd w))) x y z)
  have he := hAnti (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ)∈Icc 0 1 by constructor <;> norm_num) (by norm_num)
  simpa only [f,zero_mul,add_zero,one_mul] using he

/-- The plus-minus-free response decreases when a common nonnegative
field is added, comparing the two Gibbs laws along the same interpolation. -/
theorem ordered_ising_boundary_response_between_fields (hGHS : OrderedFiniteFerromagneticIsingGHS)
    (src dst : E→V) (J : E→ℝ) (h k B : V→ℝ) (hJ : ∀e,0≤J e)
    (hh : ∀z,0≤h z) (hk : ∀z,h z≤k z) (hB : ∀z,0≤B z) (x : V) :
    let μ (f : V→ℝ) := disorderedIsingMean src dst J f (fun σ=>spin (σ x))
    0≤μ (k+B)-μ k ∧ μ (k+B)-μ k≤μ (h+B)-μ h := by
  intro μ
  let _ : Nonempty V := ⟨x⟩
  let d := fun z=>k z-h z
  have hd (z : V) : 0≤d z := sub_nonneg.mpr (hk z)
  constructor
  · apply sub_nonneg.mpr
    exact disorderedIsingSpinMean_order src dst J k (k+B) hJ
      (fun z=>le_add_of_nonneg_right (hB z)) x
  let f t := μ (fun z=>h z+B z+t*d z)-μ (fun z=>h z+t*d z)
  have hDer t := (ordered_ising_affine_spin_mean_derivative src dst J (h+B) d x t).sub
    (ordered_ising_affine_spin_mean_derivative src dst J h d x t)
  have hAnti : AntitoneOn f (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _=>(hDer t).continuousAt.continuousWithinAt)
      (fun t _=>(hDer t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    rw [(hDer t).deriv]
    apply sub_nonpos.mpr
    apply Finset.sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (hd z)
    have h₁ : (fun w=>h w+t*d w+B w)=(fun w=>(h+B) w+t*d w) := by
      funext w
      simp only [Pi.add_apply]
      ring
    rw [←h₁]
    exact ordered_ising_spin_cov_antitone_of_GHS hGHS src dst J _ B hJ
      (fun w=>add_nonneg (hh w) (mul_nonneg ht' (hd w))) hB x z
  have he := hAnti (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ)∈Icc 0 1 by constructor <;> norm_num) (by norm_num)
  have h₀ : (fun z=>h z+B z+0*d z)=h+B := by funext z; simp
  have h₁ : (fun z=>h z+B z+1*d z)=k+B := by funext z; simp only [d,one_mul,Pi.add_apply]; ring
  have h₂ : (fun z=>h z+1*d z)=k := by funext z; simp [d]
  change μ (fun z=>h z+B z+1*d z)-μ (fun z=>h z+1*d z)≤
    μ (fun z=>h z+B z+0*d z)-μ (fun z=>h z+0*d z) at he
  have h₃ : (fun z=>h z+0*d z)=h := by funext z; simp
  rwa [h₀,h₁,h₂,h₃] at he

end Ising
end TFIMCKG
