module
public import TFIMCKG.ExteriorLRFlowBall

/-! Reversing a true path on the unit parameter interval does not increase
the shell norms. This yields the opposite Heisenberg orientation with
exactly the same propagation constants. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {ι j : Type*} [Fintype ι] [DecidableEq ι] [Fintype j]

theorem exterior_lr_reverse_parameter_mem {t s : ℝ}
    (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) : t-t*s∈Icc (0:ℝ) 1 := by
  have h₁ := mul_nonneg ht.1 hs.1
  have h₂ := mul_le_mul_of_nonneg_left hs.2 ht.1
  exact ⟨by linarith only [h₂],by linarith only [h₁,ht.2]⟩

theorem exterior_lr_reverse_scaled_clm_flow
    (U T : ℝ→ExteriorLROp ι)
    (hU0 : U 0=1)
    (hU : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt U (T s*U s) (Icc (0:ℝ) 1) s)
    (hUnit : ∀s∈Icc (0:ℝ) 1,star (U s)*U s=1 ∧ U s*star (U s)=1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let r s := t-t*s
    let W s := U (r s)*star (U t)
    let T' s := (-t:ℝ) • T (r s)
    W 0=1 ∧ W 1=star (U t) ∧ ∀s∈Icc (0:ℝ) 1,
      HasDerivWithinAt W (T' s*W s) (Icc (0:ℝ) 1) s ∧
      star (W s)*W s=1 ∧ W s*star (W s)=1 := by
  intro r W T'
  have hr : MapsTo r (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) := fun s hs=>
    exterior_lr_reverse_parameter_mem ht hs
  have hr0 : r 0=t := by simp [r]
  have hr1 : r 1=0 := by simp [r]
  refine ⟨?_,?_,fun s hs=>⟨?_,?_,?_⟩⟩
  · simpa only [W,hr0] using (hUnit t ht).2
  · simp [W,hr1,hU0]
  · have hd₀ : HasDerivWithinAt r (-t) (Icc (0:ℝ) 1) s := by
      have he := ((hasDerivAt_const s t).sub ((hasDerivAt_id s).const_mul t)).hasDerivWithinAt
        (s := Icc (0:ℝ) 1)
      convert he using 1 <;> simp [r, Pi.sub_def]
    have hd := ((hU (r s) (hr hs)).scomp s hd₀ hr).mul_const (star (U t))
    have hh : ((-t:ℝ) • (T (r s)*U (r s)))*star (U t)=T' s*W s := by
      unfold T' W
      rfl
    change HasDerivWithinAt W _ (Icc (0:ℝ) 1) s at hd
    exact hh ▸ hd
  · unfold W
    rw [star_mul,star_star]
    calc
      _ = U t*(star (U (r s))*U (r s))*star (U t) := by noncomm_ring
      _ = 1 := by rw [(hUnit (r s) (hr hs)).1,mul_one,(hUnit t ht).2]
  · unfold W
    rw [star_mul,star_star]
    calc
      _ = U (r s)*(star (U t)*U t)*star (U (r s)) := by noncomm_ring
      _ = 1 := by rw [(hUnit t ht).1,mul_one,(hUnit (r s) (hr hs)).2]

theorem exterior_lr_real_smul_doubled_support {S : Set ι} {A : ExteriorLROp ι}
    (hA : exteriorDoubledLocalCLM S A) (v : ℝ) :
    exteriorDoubledLocalCLM S (v • A) := by
  change exteriorDoubledLocalCLM S ((v:ℂ) • A)
  exact exterior_doubled_local_clm_smul hA _

theorem exterior_lr_reverse_layered_clm_flow
    (U T : ℝ→ExteriorLROp ι) (Φ : j→ℝ→ExteriorLROp ι) (Z : j→Finset ι) (J : j→ℝ)
    (hU0 : U 0=1)
    (hU : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt U (T s*U s) (Icc (0:ℝ) 1) s)
    (hUnit : ∀s∈Icc (0:ℝ) 1,star (U s)*U s=1 ∧ U s*star (U s)=1)
    (hSum : ∀s∈Icc (0:ℝ) 1,T s=∑a,Φ a s)
    (hΦc : ∀a,ContinuousOn (Φ a) (Icc (0:ℝ) 1))
    (hΦs : ∀a,∀s∈Icc (0:ℝ) 1,star (Φ a s)=-Φ a s)
    (hΦn : ∀a,∀s∈Icc (0:ℝ) 1,‖Φ a s‖≤J a)
    (hΦloc : ∀a,∀s∈Icc (0:ℝ) 1,exteriorDoubledLocalCLM (Z a:Set ι) (Φ a s))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let r s := t-t*s
    let W s := U (r s)*star (U t)
    let T' s := (-t:ℝ) • T (r s)
    let Φ' a s := (-t:ℝ) • Φ a (r s)
    W 0=1 ∧ W 1=star (U t) ∧
    (∀s∈Icc (0:ℝ) 1,HasDerivWithinAt W (T' s*W s) (Icc (0:ℝ) 1) s) ∧
    (∀s∈Icc (0:ℝ) 1,star (W s)*W s=1 ∧ W s*star (W s)=1) ∧
    (∀s∈Icc (0:ℝ) 1,T' s=∑a,Φ' a s) ∧
    (∀a,ContinuousOn (Φ' a) (Icc (0:ℝ) 1)) ∧
    (∀a,∀s∈Icc (0:ℝ) 1,star (Φ' a s)=-Φ' a s) ∧
    (∀a,∀s∈Icc (0:ℝ) 1,‖Φ' a s‖≤J a) ∧
    (∀a,∀s∈Icc (0:ℝ) 1,exteriorDoubledLocalCLM (Z a:Set ι) (Φ' a s)) := by
  intro r W T' Φ'
  have hr : MapsTo r (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) := fun s hs=>
    exterior_lr_reverse_parameter_mem ht hs
  have hrc : Continuous r := by unfold r; fun_prop
  obtain ⟨h0,h1,hW⟩ := exterior_lr_reverse_scaled_clm_flow U T hU0 hU hUnit ht
  refine ⟨h0,h1,fun s hs=>(hW s hs).1,fun s hs=>(hW s hs).2,?_,?_,?_,?_,?_⟩
  · intro s hs; unfold T' Φ'; rw [hSum _ (hr hs),Finset.smul_sum]
  · intro a; exact ((hΦc a).comp hrc.continuousOn hr).const_smul (-t:ℝ)
  · intro a s hs
    change star (((-t:ℝ):ℂ) • Φ a (r s))=-(((-t:ℝ):ℂ) • Φ a (r s))
    rw [star_smul,show star (((-t:ℝ):ℂ))=(((-t:ℝ):ℂ)) by simp,hΦs a _ (hr hs),smul_neg]
  · intro a s hs
    unfold Φ'
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hΦn a _ (hr hs))
  · intro a s hs
    exact exterior_lr_real_smul_doubled_support (hΦloc a _ (hr hs)) _

end TFIMCKG
