module
public import TFIMCKG.TransportLocalFlow
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.NoncommRing

/-! Time-dependent commutator Duhamel estimate. The homogeneous part is
removed by an exact auxiliary unitary, not by an extensive Grönwall bound.
This is a finite-matrix result and does not assume a TFIM locality theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal

section MatrixFlow
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def exteriorLRComm (A B : Matrix n n ℂ) : Matrix n n ℂ := A*B-B*A

theorem exterior_lr_comm_norm (A B : Matrix n n ℂ) :
    ‖exteriorLRComm A B‖≤2*‖A‖*‖B‖ := by
  unfold exteriorLRComm
  calc
    _ ≤ ‖A*B‖+‖B*A‖ := norm_sub_le ..
    _ ≤ ‖A‖*‖B‖+‖B‖*‖A‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ = _ := by ring

theorem exterior_lr_matrix_skew_flow_on_unit (T : ℝ→Matrix n n ℂ)
    (hc : ContinuousOn T (Icc (0:ℝ) 1))
    (hs : ∀s∈Icc (0:ℝ) 1,(T s)ᴴ=-T s) :
    ∃ W : ℝ→Matrix n n ℂ,W 0=1 ∧ ∀s∈Icc (0:ℝ) 1,
      HasDerivWithinAt W (T s*W s) (Icc (0:ℝ) 1) s ∧
      (W s)ᴴ*W s=1 ∧ W s*(W s)ᴴ=1 := by
  let p := projIcc (0:ℝ) 1 (by norm_num)
  let U s := T (p s)
  have hu : Continuous U := hc.domRestrict.comp continuous_projIcc
  have hEq (s : ℝ) (ht : s∈Icc (0:ℝ) 1) : U s=T s := by
    unfold U p
    rw [projIcc_of_mem _ ht]
  obtain ⟨c,hh⟩ := isCompact_Icc.bddAbove_image hc.norm
  let K : ℝ≥0 := ⟨max c 0,le_max_right ..⟩
  have hK (s : ℝ) : ‖U s‖≤K :=
    (hh ⟨p s,(p s).property,rfl⟩).trans (le_max_left ..)
  obtain ⟨W,hW0,hW⟩ := transportFlow_matrix_unitary_exists U hu K hK
    (fun s ht=>by simpa only [hEq s ht] using hs s ht)
  exact ⟨W,hW0,fun s ht=>by simpa only [hEq s ht] using hW s ht⟩

theorem exterior_lr_unitary_conjugation_norm (U A : Matrix n n ℂ)
    (hU : Uᴴ*U=1) : ‖Uᴴ*A*U‖=‖A‖ := by
  have h : U ∈ unitary (Matrix n n ℂ) := Matrix.mem_unitaryGroup_iff'.mpr hU
  have hc : Uᴴ ∈ unitary (Matrix n n ℂ) := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (Uᴴ)ᴴ*Uᴴ=1
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hU
  rw [CStarRing.norm_mul_mem_unitary _ h,CStarRing.norm_mem_unitary_mul _ hc]

/-- Integrate an inhomogeneous commutator after removing its skew part.
The real majorant is a deterministic function, not a supremum over tests. -/
theorem exterior_lr_norm_of_skew_inhomogeneous
    (f G R : ℝ→Matrix n n ℂ) (b : ℝ→ℝ)
    (hG : ContinuousOn G (Icc (0:ℝ) 1)) (hGs : ∀s∈Icc (0:ℝ) 1,(G s)ᴴ=-G s)
    (hf : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt f
      (exteriorLRComm (f s) (G s)+R s) (Icc (0:ℝ) 1) s)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hb : IntervalIntegrable b volume 0 t) (hR : ∀s∈Icc (0:ℝ) t,‖R s‖≤b s) :
    ‖f t‖≤‖f 0‖+∫ s in (0:ℝ)..t,b s := by
  let sI := Icc (0:ℝ) 1
  have hsub : Icc (0:ℝ) t ⊆ sI := Icc_subset_Icc_right ht.2
  obtain ⟨W,hW0,hW⟩ := exterior_lr_matrix_skew_flow_on_unit (fun s=>-G s) hG.neg
    (fun s hs=>by simp only [Matrix.conjTranspose_neg,hGs s hs])
  let F s := (W s)ᴴ*f s*W s
  have hF (s : ℝ) (hs : s∈sI) :
      HasDerivWithinAt F ((W s)ᴴ*R s*W s) sI s := by
    have hw := (hW s hs).1
    have hd := (hw.star.mul (hf s hs)).mul hw
    have he :
        (star ((-G s)*W s)*f s+(W s)ᴴ*(exteriorLRComm (f s) (G s)+R s))*W s+
          (W s)ᴴ*f s*((-G s)*W s)=(W s)ᴴ*R s*W s := by
      rw [star_mul,star_neg]
      change ((W s)ᴴ*(-(G s)ᴴ)*f s+(W s)ᴴ*(exteriorLRComm (f s) (G s)+R s))*W s+
          (W s)ᴴ*f s*((-G s)*W s)=(W s)ᴴ*R s*W s
      rw [hGs s hs,neg_neg]
      unfold exteriorLRComm
      noncomm_ring
    change HasDerivWithinAt F _ sI s at hd
    exact he ▸ hd
  have hFA (s : ℝ) (hs : s∈Ioo (0:ℝ) t) :
      HasDerivAt F ((W s)ᴴ*R s*W s) s :=
    (hF s (hsub (mem_Icc_of_Ioo hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  have hnorm : ‖F t-F 0‖≤∫ s in (0:ℝ)..t,b s := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le ht.1
    · exact fun s hs=>(hF s (hsub hs)).continuousWithinAt.mono hsub
    · exact fun s hs=>(hFA s hs).differentiableAt.differentiableWithinAt
    · filter_upwards [] with s hs
      rw [(hFA s hs).deriv,exterior_lr_unitary_conjugation_norm _ _ (hW s (hsub (mem_Icc_of_Ioo hs))).2.1]
      exact hR s (mem_Icc_of_Ioo hs)
    · exact hb
  have h0 : F 0=f 0 := by simp [F,hW0]
  calc
    ‖f t‖ = ‖F t‖ := (exterior_lr_unitary_conjugation_norm _ _ (hW t ht).2.1).symm
    _ ≤ ‖F t-F 0‖+‖F 0‖ := by
      calc
        _ = ‖(F t-F 0)+F 0‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le ..
    _ ≤ _ := by
      rw [add_comm (‖f 0‖)]
      exact add_le_add hnorm (congrArg norm h0).le

def exteriorLRHeis (U A : Matrix n n ℂ) : Matrix n n ℂ := Uᴴ*A*U

theorem exterior_lr_heis_mul (U A B : Matrix n n ℂ) (hU : U*Uᴴ=1) :
    exteriorLRHeis U (A*B)=exteriorLRHeis U A*exteriorLRHeis U B := by
  unfold exteriorLRHeis
  calc
    _ = Uᴴ*A*(U*Uᴴ)*B*U := by rw [hU,mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

theorem exterior_lr_heis_comm (U A B : Matrix n n ℂ) (hU : U*Uᴴ=1) :
    exteriorLRHeis U (exteriorLRComm A B)=
      exteriorLRComm (exteriorLRHeis U A) (exteriorLRHeis U B) := by
  have he : exteriorLRHeis U (exteriorLRComm A B)=
      exteriorLRHeis U (A*B)-exteriorLRHeis U (B*A) := by
    simp only [exteriorLRComm,exteriorLRHeis,Matrix.mul_sub,Matrix.sub_mul]
  rw [he,exterior_lr_heis_mul U A B hU,exterior_lr_heis_mul U B A hU]
  rfl

theorem exterior_lr_heis_hasDerivWithinAt
    (U : ℝ→Matrix n n ℂ) (A T : Matrix n n ℂ) {I : Set ℝ} {s : ℝ}
    (hU : HasDerivWithinAt U (T*U s) I s) (hTs : Tᴴ=-T) :
    HasDerivWithinAt (fun r=>exteriorLRHeis (U r) A)
      (exteriorLRHeis (U s) (exteriorLRComm A T)) I s := by
  have h := (hU.star.mul_const A).mul hU
  have he : (star (T*U s)*A)*U s+((U s)ᴴ*A)*(T*U s)=
      exteriorLRHeis (U s) (exteriorLRComm A T) := by
    rw [star_mul]
    change ((U s)ᴴ*Tᴴ*A)*U s+((U s)ᴴ*A)*(T*U s)=_
    rw [hTs]
    unfold exteriorLRHeis exteriorLRComm
    noncomm_ring
  change HasDerivWithinAt (fun r=>exteriorLRHeis (U r) A) _ I s at h
  exact he ▸ h

/-- Conditional localized real-time commutator inequality. The exact
commutator with the full generator agrees with that of its overlap sum.
This overlap identity will be discharged from the support algebra. -/
theorem exterior_lr_local_commutator_duhamel
    (U T Tₓ : ℝ→Matrix n n ℂ) (A B : Matrix n n ℂ)
    (hU0 : U 0=1)
    (hU : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt U (T s*U s) (Icc (0:ℝ) 1) s)
    (hUright : ∀s∈Icc (0:ℝ) 1,U s*(U s)ᴴ=1)
    (hT : ∀s∈Icc (0:ℝ) 1,(T s)ᴴ=-T s)
    (hTₓc : ContinuousOn Tₓ (Icc (0:ℝ) 1))
    (hTₓs : ∀s∈Icc (0:ℝ) 1,(Tₓ s)ᴴ=-Tₓ s)
    (hoverlap : ∀s∈Icc (0:ℝ) 1,exteriorLRComm A (T s)=exteriorLRComm A (Tₓ s))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (b : ℝ→ℝ) (hb : IntervalIntegrable b volume 0 t)
    (hR : ∀s∈Icc (0:ℝ) t, ‖exteriorLRComm (exteriorLRHeis (U s) A)
      (exteriorLRComm (exteriorLRHeis (U s) (Tₓ s)) B)‖≤b s) :
    ‖exteriorLRComm (exteriorLRHeis (U t) A) B‖≤‖exteriorLRComm A B‖+∫ s in (0:ℝ)..t,b s := by
  let I := Icc (0:ℝ) 1
  let A₀ s := exteriorLRHeis (U s) A
  let G s := exteriorLRHeis (U s) (Tₓ s)
  let f s := exteriorLRComm (A₀ s) B
  let R s := exteriorLRComm (A₀ s) (exteriorLRComm (G s) B)
  have hUc : ContinuousOn U I := fun s hs=>(hU s hs).continuousWithinAt
  have hGc : ContinuousOn G I := (hUc.star.mul hTₓc).mul hUc
  have hGs (s : ℝ) (hs : s∈I) : (G s)ᴴ=-G s := by
    unfold G exteriorLRHeis
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hTₓs s hs]
    noncomm_ring
  have hf (s : ℝ) (hs : s∈I) :
      HasDerivWithinAt f (exteriorLRComm (f s) (G s)+R s) I s := by
    have hd := exterior_lr_heis_hasDerivWithinAt U A (T s) (hU s hs) (hT s hs)
    rw [hoverlap s hs,exterior_lr_heis_comm _ _ _ (hUright s hs)] at hd
    have h := (hd.mul_const B).sub (hd.const_mul B)
    have he : exteriorLRComm (exteriorLRComm (A₀ s) (G s)) B=
        exteriorLRComm (f s) (G s)+R s := by
      unfold f R exteriorLRComm
      noncomm_ring
    change HasDerivWithinAt f (exteriorLRComm (exteriorLRComm (A₀ s) (G s)) B) I s at h
    exact he ▸ h
  have h := exterior_lr_norm_of_skew_inhomogeneous f G R b hGc hGs hf ht hb hR
  have h0 : f 0=exteriorLRComm A B := by simp [f,A₀,exteriorLRHeis,hU0]
  rw [h0] at h
  exact h

/-- The reverse conjugation at physical time t is the ordinary
Heisenberg orientation at parameter 1 for the reversed, rescaled
generator. Its shell norms are multiplied by exactly t. -/
theorem exterior_lr_reverse_scaled_flow
    (U T : ℝ→Matrix n n ℂ) (hU0 : U 0=1)
    (hU : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt U (T s*U s) (Icc (0:ℝ) 1) s)
    (hUnit : ∀s∈Icc (0:ℝ) 1,(U s)ᴴ*U s=1 ∧ U s*(U s)ᴴ=1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let r s := t-t*s
    let W s := U (r s)*(U t)ᴴ
    let T' s := (-t:ℝ) • T (r s)
    W 0=1 ∧ W 1=(U t)ᴴ ∧ ∀s∈Icc (0:ℝ) 1,
      HasDerivWithinAt W (T' s*W s) (Icc (0:ℝ) 1) s ∧
      (W s)ᴴ*W s=1 ∧ W s*(W s)ᴴ=1 := by
  intro r W T'
  have hr (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : r s∈Icc (0:ℝ) 1 := by
    have hlo := mul_nonneg ht.1 hs.1
    have hhi := mul_le_mul_of_nonneg_left hs.2 ht.1
    refine ⟨?_,?_⟩ <;> dsimp [r] <;> linarith only [ht.1,ht.2,hlo,hhi]
  have hr0 : r 0=t := by simp [r]
  have hr1 : r 1=0 := by simp [r]
  have hW0 : W 0=1 := by simpa only [W,hr0] using (hUnit t ht).2
  have hW1 : W 1=(U t)ᴴ := by simp [W,hr1,hU0]
  refine ⟨hW0,hW1,fun s hs=>⟨?_,?_,?_⟩⟩
  · have hd₀ : HasDerivWithinAt r (-t) (Icc (0:ℝ) 1) s := by
      have he := ((hasDerivAt_const s t).sub ((hasDerivAt_id s).const_mul t)).hasDerivWithinAt (s := Icc (0:ℝ) 1)
      convert he using 1 <;> simp [r, Pi.sub_def]
    have hmaps : MapsTo r (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) := fun z hz=>hr z hz
    have hd := ((hU (r s) (hr s hs)).scomp s hd₀ hmaps).mul_const (U t)ᴴ
    have hh : ((-t:ℝ) • (T (r s)*U (r s)))*(U t)ᴴ=T' s*W s := by
      unfold T' W
      simp only [smul_mul_assoc,mul_assoc]
    change HasDerivWithinAt W _ (Icc (0:ℝ) 1) s at hd
    exact hh ▸ hd
  · unfold W
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = U t*((U (r s))ᴴ*U (r s))*(U t)ᴴ := by noncomm_ring
      _ = 1 := by rw [(hUnit (r s) (hr s hs)).1,mul_one,(hUnit t ht).2]
  · unfold W
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = U (r s)*((U t)ᴴ*U t)*(U (r s))ᴴ := by noncomm_ring
      _ = 1 := by rw [(hUnit t ht).1,mul_one,(hUnit (r s) (hr s hs)).2]

end MatrixFlow
end TFIMCKG
