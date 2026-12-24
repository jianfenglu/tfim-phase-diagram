module
public import TFIMCKG.SpinLightCone
public import TFIMCKG.PhysicalPairedTensor

/-! First-spatial-support version of the bounded interaction light cone.
Taking the site carrier to be the paired register covers an arbitrary
central doubled operator, not just a single Pauli multiplication. The
arbitrary remote modification is separated from the bounded crossing
labels in the central boundary-Duhamel theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

theorem exterior_far_spinComm_exp_from_region (active : Finset τ) (supp : τ → Finset ι)
    (D : τ → SpinCutMatrix ι) (X : Finset ι) (B : SpinCutMatrix ι)
    (hsupp : ∀ i, D i ∈ spinCutAlgebra (supp i : Set ι)) (hD : ∀ i, (D i).IsHermitian)
    (hB : B ∈ spinCutAlgebra (X : Set ι))
    (M : ℝ) (hM : 0 ≤ M) (hn : ∀ i, ‖D i‖ ≤ M)
    (deg : ℕ) (hdeg : ∀ j, (Finset.univ.filter fun i => j ∈ spinTouch active supp i).card ≤ deg)
    (d : τ → ℝ) (hd0 : ∀ i, ¬ Disjoint X (supp i) → d i = 0)
    (hstep : ∀ i j, j ∈ spinTouch active supp i → d i ≤ d j + 1)
    (μ : ℝ) (hμ : 0 ≤ μ) (t : ℝ) (C : Finset τ) (r : ℝ) (hfar : ∀ i ∈ C, r ≤ d i) :
    (∑ i ∈ C, lightConeComm (spinActiveHamiltonian active D) (D i) B t) ≤
      ((Finset.univ.filter fun j => ¬ Disjoint X (supp j)).card : ℝ) * (2*M*‖B‖) *
        Real.exp ((deg*(2*M)*Real.exp μ)*|t| - μ*r) := by
  classical
  let N := spinTouch active supp
  let w := fun i => Real.exp (μ * d i)
  let v : ℝ := deg*(2*M)*Real.exp μ
  have hw (i : τ) : 0 < w i := Real.exp_pos _
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hcol (j : τ) : (∑ i, if j ∈ N i then w i * (2*‖D i‖) else 0) ≤ v*w j := by
    let C := Finset.univ.filter (fun i => j ∈ N i)
    rw [← Finset.sum_filter]
    change (∑ i ∈ C, w i * (2*‖D i‖)) ≤ _
    have hc (i : τ) (hi : i ∈ C) : w i ≤ w j * Real.exp μ := by
      rw [show w j * Real.exp μ = Real.exp (μ*(d j+1)) by simp [w, mul_add, Real.exp_add]]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hstep i j (Finset.mem_filter.mp hi).2) hμ)
    calc
      _ ≤ ∑ _i ∈ C, ((w j*Real.exp μ)*(2*M)) := Finset.sum_le_sum fun i hi =>
        mul_le_mul (hc i hi) (mul_le_mul_of_nonneg_left (hn i) (by norm_num)) (by positivity)
          (mul_nonneg (hw j).le (Real.exp_pos _).le)
      _ = (C.card : ℝ) * ((w j*Real.exp μ)*(2*M)) := by simp
      _ ≤ (deg : ℝ) * ((w j*Real.exp μ)*(2*M)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg j)) (by dsimp [w]; positivity)
      _ = _ := by dsimp [v]; ring
  have hall := spinComm_weighted active supp D B hsupp hD w (fun j => (hw j).le) v hv hcol t
  have hm (j : τ) : w j*‖D j * B - B*D j‖ ≤ if ¬ Disjoint X (supp j) then 2*M*‖B‖ else 0 := by
    by_cases hj : ¬ Disjoint X (supp j)
    · simp only [ite_eq_left hj]
      rw [show w j = 1 by simp [w, hd0 j hj], one_mul]
      calc
        _ ≤ _ := norm_sub_le _ _
        _ ≤ ‖D j‖*‖B‖ + ‖B‖*‖D j‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2*‖D j‖*‖B‖ := by ring
        _ ≤ _ := by gcongr; exact hn j
    · have hd : Disjoint X (supp j) := Classical.not_not.mp hj
      have hcom := commute_of_spinCutAlgebra_disjoint (Finset.disjoint_coe.mpr hd.symm)
          (hsupp j) hB
      simp [ite_eq_right hj, hcom.eq]
  have hsource := Finset.sum_le_sum (s := Finset.univ) fun j _ => hm j
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsource
  have hfarSum : Real.exp (μ*r) * (∑ i ∈ C, lightConeComm (spinActiveHamiltonian active D) (D i) B t)
      ≤ ∑ i, w i * lightConeComm (spinActiveHamiltonian active D) (D i) B t := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ C, w i * lightConeComm (spinActiveHamiltonian active D) (D i) B t :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hfar i hi) hμ)) (norm_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        (fun i _ _ => mul_nonneg (hw i).le (norm_nonneg _))
  apply (le_of_mul_le_mul_left ?_ (Real.exp_pos (μ*r)))
  calc
    _ ≤ _ := hfarSum.trans hall
    _ ≤ _ := mul_le_mul_of_nonneg_right hsource (Real.exp_pos _).le
    _ = _ := by
      dsimp [v]
      rw [Real.exp_sub]
      field_simp

/-- The remote addition F cancels exactly, however large its norm.
Only the actual bounded terms crossing the central collar enter. -/
theorem exterior_far_central_Duhamel
    (H G F A : SpinCutMatrix ι) (hH : H.IsHermitian)
    (D : τ→SpinCutMatrix ι) (C : Finset τ)
    (S : Finset ι) (hG : G∈spinCutAlgebra (S:Set ι))
    (hA : A∈spinCutAlgebra (S:Set ι))
    (hF : F∈spinCutAlgebra ((S:Set ι)ᶜ))
    (hSplit : H-G=(∑ j∈C,D j)+F)
    (t E : ℝ) (hCross : ∀s∈uIcc 0 t,(∑ j∈C,lightConeComm G (D j) A s)≤E) :
    ‖heisenbergTime H A t-heisenbergTime G A t‖≤|t| *E := by
  have hdis : Disjoint ((S:Set ι)ᶜ) (S:Set ι) := disjoint_compl_left
  have hFG := commute_of_spinCutAlgebra_disjoint hdis hF hG
  have hFA := commute_of_spinCutAlgebra_disjoint hdis hF hA
  apply norm_realTimeCut_sub_le_abs_mul H G A hH t E
  intro s hs
  let Y := heisenbergTime G A s
  have hFY : F*Y=Y*F := (commute_heisenbergTime_of_commute hFG hFA s).eq
  change ‖(G-H)*Y-Y*(G-H)‖≤E
  rw [←neg_sub H G,neg_mul,mul_neg,neg_sub_neg,norm_sub_rev,hSplit,
    add_mul,mul_add,add_sub_add_comm,hFY,sub_self,add_zero,Finset.sum_mul,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (hCross s hs)

theorem exterior_far_spin_support_mono {X Y : Set ι} (hXY : X⊆Y)
    {A : SpinCutMatrix ι} (hA : A∈spinCutAlgebra X) :
    A∈spinCutAlgebra Y := by
  apply Algebra.adjoin_mono _ hA
  rintro _ ⟨x,hx,h⟩
  exact ⟨x,hXY hx,h⟩

/-- This is the norm-uniform inverse cut supplier for a finite list of
bounding interactions. The site carrier may already be the paired
register; the arbitrary change F stays out of all norm estimates. -/
theorem exterior_far_central_lightCone
    (H F A : SpinCutMatrix ι) (hH : H.IsHermitian)
    (active C : Finset τ) (X S : Finset ι) (hXS : X⊆S)
    (supp : τ→Finset ι) (D : τ→SpinCutMatrix ι)
    (hDs : ∀i,D i∈spinCutAlgebra (supp i:Set ι))
    (hDH : ∀i,(D i).IsHermitian)
    (hS : ∀i∈active,supp i⊆S)
    (hA : A∈spinCutAlgebra (X:Set ι))
    (hF : F∈spinCutAlgebra ((S:Set ι)ᶜ))
    (M : ℝ) (hM : 0≤M) (hDM : ∀i,‖D i‖≤M)
    (k : ℕ) (hk : ∀j,(Finset.univ.filter (fun i=>j∈spinTouch active supp i)).card≤k)
    (d : τ→ℝ) (h0 : ∀i,¬Disjoint X (supp i)→d i=0)
    (hStep : ∀i j,j∈spinTouch active supp i→d i≤d j+1)
    (r : ℝ) (hR : ∀i∈C,r≤d i)
    (hSplit : H-spinActiveHamiltonian active D=(∑i∈C,D i)+F)
    (t : ℝ) :
    let G := spinActiveHamiltonian active D
    let P := heisenbergTime G A t
    let N : ℝ := (Finset.univ.filter (fun i=>¬Disjoint X (supp i))).card
    P∈spinCutAlgebra (S:Set ι) ∧
    ‖heisenbergTime H A t-P‖≤
      |t| *(N*(2*M*‖A‖)*Real.exp (((k:ℝ)*(2*M)*Real.exp 1)*|t|-r)) := by
  intro G P N
  have hGS : G∈spinCutAlgebra (S:Set ι) := by
    unfold G spinActiveHamiltonian
    apply Subalgebra.sum_mem
    intro i hi
    exact exterior_far_spin_support_mono (by exact hS i hi) (hDs i)
  have hAS : A∈spinCutAlgebra (S:Set ι) := exterior_far_spin_support_mono (by exact hXS) hA
  refine ⟨heisenbergTime_mem_spinCutAlgebra _ hGS hAS t,?_⟩
  apply exterior_far_central_Duhamel H G F A hH D C S hGS hAS hF hSplit
  intro s hs
  have he := exterior_far_spinComm_exp_from_region active supp D X A hDs hDH hA
    M hM hDM k hk d h0 hStep 1 zero_le_one s C r hR
  have habs : |s|≤|t| := by
    rcases mem_uIcc.mp hs with ⟨h0,h1⟩|⟨h0,h1⟩
    · simpa only [abs_of_nonneg h0,abs_of_nonneg (h0.trans h1)] using h1
    · simpa only [abs_of_nonpos h1,abs_of_nonpos (h0.trans h1)] using neg_le_neg h0
  apply he.trans
  simp only [one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left habs (by positivity)) _

end TFIMCKG
