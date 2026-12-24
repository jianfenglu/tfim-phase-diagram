module
public import TFIMCKG.ExteriorLocalizedTransportTerm

/-! An exact supported truncation bound for the transport series and
a volume-independent dyadic exponential-tail estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exterior_doubled_local_clm_finsum {k : Type*} {S : Set ι}
    (l : Finset k) (A : k→(ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι))
    (hA : ∀i∈l,exteriorDoubledLocalCLM S (A i)) :
    exteriorDoubledLocalCLM S (∑ i∈l,A i) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    simpa using (show exteriorDoubledLocalCLM S (0:ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι)
      from ⟨0,(spinDoubledAlgebra S).zero_mem,fun X=>by simp⟩)
  | @insert j l hj ih =>
    rw [Finset.sum_insert hj]
    exact exterior_doubled_local_clm_add (hA j (Finset.mem_insert_self _ _))
      (ih fun i hi=>hA i (Finset.mem_insert_of_mem hi))

theorem exterior_local_supported_series_prefix {S : Set ι} (N : ℕ)
    (T U : ℕ→(ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι))
    (hT : Summable (fun j=>‖T j‖))
    (hU : ∀j<N,exteriorDoubledLocalCLM S (U j)) :
    exteriorDoubledLocalCLM S (∑ j∈Finset.range N,U j) ∧
    ‖(∑' j,T j)-(∑ j∈Finset.range N,U j)‖≤
      (∑ j∈Finset.range N, ‖T j-U j‖)+(∑' j,‖T (j+N)‖) := by
  refine ⟨exterior_doubled_local_clm_finsum _ U (fun j hj=>hU j (Finset.mem_range.mp hj)),?_⟩
  have hNormAdd : Summable (fun j=>‖T (j+N)‖) := (summable_nat_add_iff N).mpr hT
  rw [←hT.of_norm.sum_add_tsum_nat_add N,add_comm (∑ j∈Finset.range N,T j),add_sub_assoc,
    ←Finset.sum_sub_distrib]
  apply (norm_add_le _ _).trans
  exact (add_le_add (norm_tsum_le_tsum_norm hNormAdd) (norm_sum_le _ _)).trans_eq (add_comm _ _)

theorem exterior_dyadic_radius_add_offset (R₀ : ℕ) (hR₀ : 0<R₀) (m n : ℕ) :
    exteriorDyadicRadius R₀ m+n≤exteriorDyadicRadius R₀ (m+n) := by
  let a := exteriorDyadicRadius R₀ m
  have ha : 1≤a := Nat.mul_pos (Nat.pow_pos (by norm_num)) hR₀
  have hn : n+1 ≤ (2:ℕ)^n := Nat.lt_pow_self (by norm_num)
  have h : n≤n*a := by simpa only [mul_one] using Nat.mul_le_mul_left n ha
  have he : exteriorDyadicRadius R₀ (m+n)=a*2^n := by
    unfold a exteriorDyadicRadius
    rw [pow_add]
    ring
  rw [he]
  change a+n≤a*2^n
  calc
    _ ≤ a+n*a := Nat.add_le_add_left h a
    _ = a*(n+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left a hn

theorem exterior_dyadic_exponential_tail (R₀ : ℕ) (hR₀ : 0<R₀) (c : ℝ) (hc : 0<c) (m : ℕ) :
    (∑' n : ℕ,Real.exp (-c*(exteriorDyadicRadius R₀ (m+n):ℝ)))≤
      Real.exp (-c*(exteriorDyadicRadius R₀ m:ℝ))/(1-Real.exp (-c)) := by
  let a := Real.exp (-c*(exteriorDyadicRadius R₀ m:ℝ))
  let q := Real.exp (-c)
  let u (n : ℕ) := Real.exp (-c*(exteriorDyadicRadius R₀ (m+n):ℝ))
  have hq : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hG : Summable (fun n : ℕ=>q^n) := summable_geometric_of_lt_one (Real.exp_pos _).le hq
  have h (n : ℕ) : u n≤a*q^n := by
    unfold u a q
    rw [←Real.exp_nat_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hu : (exteriorDyadicRadius R₀ m:ℝ)+(n:ℝ)≤(exteriorDyadicRadius R₀ (m+n):ℝ) := by
      exact_mod_cast exterior_dyadic_radius_add_offset R₀ hR₀ m n
    calc
      _ ≤ (-c)*((exteriorDyadicRadius R₀ m:ℝ)+(n:ℝ)) :=
        mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr hc.le)
      _ = _ := by ring
  have hA := hG.mul_left a
  have hU : Summable u := hA.of_nonneg_of_le (fun _=>(Real.exp_pos _).le) h
  apply (hU.tsum_le_tsum h hA).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one (Real.exp_pos _).le hq,div_eq_mul_inv]

theorem exterior_quartic_prefix_index (R₀ : ℕ) (hR₀ : 0<R₀) (D : ℝ) (hD : 1≤D) (ℓ : ℕ) :
    ∃ N : ℕ, N≤ℓ+1 ∧
      (∀ j<N,D*(1+(exteriorDyadicRadius R₀ j:ℝ))^4≤(ℓ:ℝ)) ∧
      (ℓ:ℝ)<D*(1+(exteriorDyadicRadius R₀ N:ℝ))^4 ∧
      Real.sqrt (Real.sqrt ((ℓ:ℝ)/D))<1+(exteriorDyadicRadius R₀ N:ℝ) := by
  classical
  let F (j : ℕ) := (ℓ:ℝ)<D*(1+(exteriorDyadicRadius R₀ j:ℝ))^4
  have he : F (ℓ+1) := by
    let y := (exteriorDyadicRadius R₀ (ℓ+1):ℝ)
    have hy : (ℓ:ℝ)+1≤y := by
      unfold y
      exact_mod_cast exterior_dyadic_radius_ge R₀ hR₀ (ℓ+1)
    have hr : 1≤1+y := le_add_of_nonneg_right (by dsimp only [y];positivity)
    change (ℓ:ℝ)<D*(1+y)^4
    calc
      _ < 1+y := by linarith only [hy]
      _ ≤ (1+y)^4 := le_self_pow₀ hr (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hD
  have hE : ∃ j,F j := ⟨ℓ+1,he⟩
  let N := Nat.find hE
  have hi : F N := Nat.find_spec hE
  have hN : N≤ℓ+1 := Nat.find_min' hE he
  refine ⟨N,hN,fun j hj=>le_of_not_gt (Nat.find_min hE hj),hi,?_⟩
  let y := 1+(exteriorDyadicRadius R₀ N:ℝ)
  have hy : 0≤y := by unfold y;positivity
  have hD' : 0<D := zero_lt_one.trans_le hD
  have hℓ : 0≤(ℓ:ℝ)/D := by positivity
  have h := Real.sqrt_lt_sqrt hℓ ((div_lt_iff₀ hD').mpr (by simpa [F,y,mul_comm] using hi))
  rw [show y^4=(y^2)^2 by ring,Real.sqrt_sq (sq_nonneg y)] at h
  have h' := Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) h
  rwa [Real.sqrt_sq hy] at h'

theorem exterior_localized_quartic_series
    (S : Set ι) (R₀ : ℕ) (hR₀ : 0<R₀) (D : ℝ) (hD : 1≤D) (ℓ : ℕ)
    (T U : ℕ→(ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι))
    (C c δ : ℝ) (hC : 0≤C) (hc : 0<c) (hδ : 0≤δ)
    (hT : ∀j,‖T j‖≤C*Real.exp (-c*(exteriorDyadicRadius R₀ j:ℝ)))
    (hU : ∀j,D*(1+(exteriorDyadicRadius R₀ j:ℝ))^4≤(ℓ:ℝ) →
      exteriorDoubledLocalCLM S (U j) ∧ ‖T j-U j‖≤δ) :
    ∃ V : ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι,
      exteriorDoubledLocalCLM S V ∧
      ‖(∑' j,T j)-V‖≤((ℓ:ℝ)+1)*δ+
        C*Real.exp c*Real.exp (-c*Real.sqrt (Real.sqrt ((ℓ:ℝ)/D)))/(1-Real.exp (-c)) := by
  obtain ⟨N,hN,hpre,hpost,hroot⟩ := exterior_quartic_prefix_index R₀ hR₀ D hD ℓ
  have hGeom : Summable (fun j : ℕ=>Real.exp (-c*(exteriorDyadicRadius R₀ j:ℝ))) :=
    Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc)
      (fun j=>by exact_mod_cast exterior_dyadic_radius_ge R₀ hR₀ j)
  have hSummable : Summable (fun j=>‖T j‖) :=
    (hGeom.mul_left C).of_nonneg_of_le (fun _=>norm_nonneg _) hT
  obtain ⟨hLocal,hErr⟩ := exterior_local_supported_series_prefix N T U hSummable
    (fun j hj=>(hU j (hpre j hj)).1)
  refine ⟨_,hLocal,hErr.trans (add_le_add ?_ ?_)⟩
  · have h : (∑ j∈Finset.range N,‖T j-U j‖)≤(N:ℝ)*δ := by
      apply (Finset.sum_le_sum (fun j hj=>(hU j (hpre j (Finset.mem_range.mp hj))).2)).trans_eq
      simp [nsmul_eq_mul]
    apply h.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hδ
  · have hTshift : Summable (fun j=>‖T (j+N)‖) := (summable_nat_add_iff N).mpr hSummable
    have hGshift : Summable (fun j : ℕ=>Real.exp (-c*(exteriorDyadicRadius R₀ (j+N):ℝ))) :=
      (summable_nat_add_iff N).mpr hGeom
    apply (hTshift.tsum_le_tsum (fun j=>hT (j+N)) (hGshift.mul_left C)).trans
    rw [tsum_mul_left]
    have hTail := exterior_dyadic_exponential_tail R₀ hR₀ c hc N
    simp only [Nat.add_comm N] at hTail
    apply (mul_le_mul_of_nonneg_left hTail hC).trans
    have hd : 0≤1-Real.exp (-c) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hroot.le)]

end TFIMCKG
