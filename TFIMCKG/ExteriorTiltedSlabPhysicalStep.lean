module
public import TFIMCKG.ExteriorTiltedPhysical607
public import TFIMCKG.ExteriorTiltedTrimmedPath
public import TFIMCKG.ExteriorTiltedDefectODE

/-! A short-slab interface for the literal trimmed Hamiltonian (6.4).
The analytic source bounds enter individually, indexed by actual path
labels; uncharged labels never incur the boundary restoration cost. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator Topology BigOperators

private theorem exterior_tilt_rescale_skew_bound
    {v : Type*} [Fintype v] [DecidableEq v] [Nonempty v]
    (z r : ℝ→EuclideanSpace ℂ v) (G : ℝ→ExteriorTiltPathOp v)
    (s h b a e : ℝ) (hh : 0≤h) (ha : 0≤a) (he : 0≤e)
    (hG : ContinuousOn G (Icc s (s+h)))
    (hGs : ∀u∈Icc s (s+h),star (G u)=-G u)
    (hzd : ∀u∈Icc s (s+h),HasDerivWithinAt z (G u (z u)+r u) (Icc s (s+h)) u)
    (h0 : ‖z s‖≤b)
    (hr : ∀u∈Icc s (s+h),‖r u‖≤a*‖z u‖+e) :
    ‖z (s+h)‖≤(b+h*e)*Real.exp (h*a) := by
  let p (u : ℝ) := s+h*u
  have hp : MapsTo p (Icc (0:ℝ) 1) (Icc s (s+h)) := by
    intro t ht
    exact ⟨by dsimp [p]; linarith only [mul_nonneg hh ht.1],
      by dsimp [p]; linarith only [mul_le_mul_of_nonneg_left ht.2 hh]⟩
  have hc : Continuous p := continuous_const.add (continuous_const.mul continuous_id)
  have hdp (t : ℝ) : HasDerivAt p h t := by
    simpa [p] using (((hasDerivAt_id t).const_mul h).const_add s)
  have hdpz (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun u=>z (p u))
        ((h:ℂ) • G (p t) (z (p t))+(h:ℂ) • r (p t)) (Icc (0:ℝ) 1) t := by
    have hz := (hzd (p t) (hp ht)).scomp t (hdp t).hasDerivWithinAt hp
    rw [←smul_add,Complex.coe_smul]
    exact hz
  have hbound := exterior_tilt_skew_step_bound
    (fun u=>z (p u)) (fun u=>(h:ℂ) • r (p u)) (fun u=>(h:ℂ) • G (p u))
    b (h*a) (h*e) (mul_nonneg hh ha) (mul_nonneg hh he)
    (show ContinuousOn (fun u=>(h:ℂ) • G (p u)) (Icc (0:ℝ) 1) from
      (hG.comp hc.continuousOn hp).const_smul (h:ℂ))
    (fun u hu=>by rw [star_smul,show star (h:ℂ)=(h:ℂ) by simp,hGs (p u) (hp hu),smul_neg])
    (fun u hu=>by simpa only [smul_apply] using hdpz u hu)
    (by simpa [p] using h0)
    (fun u hu=>by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
      exact (mul_le_mul_of_nonneg_left (hr (p u) (hp hu)) hh).trans_eq (by ring))
    1 (by norm_num)
  simpa [p] using hbound

set_option maxHeartbeats 800000 in
theorem exterior_tilted_literal_slab_step
    {ι q : Type*} [Fintype ι] [DecidableEq ι] [Fintype q] [DecidableEq q]
    (J C : Finset q) (hCJ : C⊆J)
    (K X : q→ℝ→SpinCutMatrix ι) (F : SpinCutMatrix ι)
    (U : ℝ→ExteriorLROp ι) (T : q→ℝ→ExteriorLROp ι) (n : ExteriorLROp ι)
    (s h init A fee e far : ℝ) (hh : 0≤h)
    (hA : 0≤A) (hFee : 0≤fee) (he : 0≤e) (hFar : 0≤far)
    (hF : F.IsHermitian) (hK : ∀j u,(K j u).IsHermitian)
    (hX : ∀j∈J,∀u∈Icc s (s+h),HasDerivAt (K j) (X j u) u)
    (hTcon : ∀j∈J,ContinuousOn (T j) (Icc s (s+h)))
    (hTskew : ∀j u,star (T j u)=-T j u)
    (hUd : ∀u∈Icc s (s+h),HasDerivWithinAt U ((∑j,T j u)*U u) (Icc s (s+h)) u) :
    let Q := exteriorTiltTrimHamiltonian J K F (s+h)
    let hQ u := exterior_tilt_trim_hermitian J K F (s+h) u hF hK
    let Ω u := gaussianVectorizeEquiv _ (gibbsSqrt (Q u) (hQ u))
    let D u := U u*n*star (U u)
    let z u := D u (Ω u)
    (‖z s‖ ≤ init) →
    (∀u∈Icc s (s+h),‖exteriorTiltCLMComm (∑j∈Finset.univ\J,T j u) (D u)‖≤far) →
    (∀u∈Icc s (s+h),∀j∈J,
      ‖D u ((exteriorNormalizedGibbsSource (hQ u) (X j u)-T j u) (Ω u))‖≤
        (A+(if j∈C then fee else 0))*‖z u‖+e) →
    ‖z (s+h)‖≤(init+h*(far+(J.card:ℝ)*e))*
      Real.exp (h*((J.card:ℝ)*A+(C.card:ℝ)*fee)) := by
  intro Q hQ Ω D z h0 hOut hActive
  let gin u := ∑j∈J,T j u
  let gout u := ∑j∈Finset.univ\J,T j u
  let src u := ∑j∈J,exteriorNormalizedGibbsSource (hQ u) (X j u)
  let err u := (gout u*D u-D u*gout u) (Ω u)+(D u*(src u-gin u)) (Ω u)
  have hSeg : ContinuousOn gin (Icc s (s+h)) := continuousOn_finsetSum _ hTcon
  have hstar (A : Finset q) (u : ℝ) : star (∑j∈A,T j u)=-(∑j∈A,T j u) := by
    calc
      _ = ∑j∈A,star (T j u) := star_sum (R:=ExteriorLROp ι) A (fun j=>T j u)
      _ = ∑j∈A,-T j u := Finset.sum_congr rfl fun j _=>hTskew j u
      _ = _ := Finset.sum_neg_distrib (fun j=>T j u)
  have hsk (u : ℝ) (_hu : u∈Icc s (s+h)) : star (gin u)=-gin u := hstar J u
  have hpart (u : ℝ) : (∑j,T j u)=gin u+gout u := by
    unfold gin gout
    rw [add_comm,Finset.sum_sdiff (Finset.subset_univ J)]
  have hD (u : ℝ) (hu : u∈Icc s (s+h)) :
      HasDerivWithinAt z (gin u (z u)+err u) (Icc s (s+h)) u := by
    have hs := exterior_tilt_trim_derivative_normalized J K X F (s+h) u hF hK
      (fun j hj=>hX j hj u hu)
    have hsrc : (∑j,exteriorNormalizedGibbsSource (hQ u) (if j∈J then X j u else 0))=src u := by
      let f j := exteriorNormalizedGibbsSource (hQ u) (X j u)
      have hf : (∑j∈J,f j)=∑j,if j∈J then f j else 0 := by
        conv_rhs => rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      change _ = ∑j∈J,f j
      rw [hf]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j∈J
      · simp only [hj,ite_true,f]
      · simp only [hj,ite_false]
        exact norm_le_zero_iff.mp (by simpa using exterior_normalized_source_norm (hQ u) (0:SpinCutMatrix ι))
    change HasDerivAt Ω ((∑j,exteriorNormalizedGibbsSource (hQ u) (if j∈J then X j u else 0)) (Ω u)) u at hs
    rw [hsrc] at hs
    exact exterior_tilt_defect_step_derivative U (fun v=>∑j,T j v) gin gout src n Ω
      (hUd u hu) (hstar Finset.univ u) (hpart u)
      hs.hasDerivWithinAt
  have herr (u : ℝ) (hu : u∈Icc s (s+h)) :
      ‖err u‖≤((J.card:ℝ)*A+(C.card:ℝ)*fee)*‖z u‖+(far+(J.card:ℝ)*e) := by
    have hΩ : ‖Ω u‖≤1 := (exterior_tilt_gibbs_vector_norm_one _ _).le
    have hforce : ‖(gout u*D u-D u*gout u) (Ω u)‖≤far :=
      ((gout u*D u-D u*gout u).le_opNorm _).trans
        ((mul_le_mul (hOut u hu) hΩ (norm_nonneg _) hFar).trans_eq (mul_one _))
    have heq : (D u*(src u-gin u)) (Ω u)=
        ∑j∈J,D u ((exteriorNormalizedGibbsSource (hQ u) (X j u)-T j u) (Ω u)) := by
      unfold src gin
      rw [←Finset.sum_sub_distrib]
      simp only [mul_apply_eq_comp,sum_apply,map_sum]
    have hfees : (∑j∈J,if j∈C then fee else 0)=(C.card:ℝ)*fee := by
      rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hCJ]
      simp [nsmul_eq_mul]
    unfold err
    apply (norm_add_le ..).trans
    rw [heq]
    apply (add_le_add hforce ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj=>hActive u hu j hj)))).trans_eq
    rw [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_add_distrib,hfees]
    simp [nsmul_eq_mul,add_assoc,add_comm]
  exact exterior_tilt_rescale_skew_bound z err gin s h init
    ((J.card:ℝ)*A+(C.card:ℝ)*fee) (far+(J.card:ℝ)*e) hh (by positivity) (by positivity)
    hSeg hsk hD h0 herr

end TFIMCKG
