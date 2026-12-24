module
public import TFIMCKG.OrderedFKWindowGoodMeshRegistration
public import TFIMCKG.OrderedFKAmbientDecodedSupport

/-! An abstract finite window of the genuine decoded ambient law has
a finite marked list with exactly its local times. The list is used
only pointwise; no measurable choice of lists is presumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set Filter
open scoped Classical BigOperators Topology

variable {V E I : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)]

theorem orderedFKDecodedTime_mem_unit {Γ : Type}
    {d : Γ→Bool} {C : OrderedFKDyadicIndex Γ→Bool} {a : Γ} {t : ℝ}
    (h : t∈orderedFKDecodedTimes d C a) : t∈Set.Ico (0:ℝ) 1 := by
  obtain ⟨j,_,hJ⟩ := h 0
  have hj := j.isLt
  have h0 : j.val=0 := by simp only [pow_zero] at hj; omega
  simpa [orderedFKDyadicCell,h0] using hJ

theorem orderedFKWindowDecodedSample_exists
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C) (f : E⊕V→OrderedFKAmbientTag) :
    ∃ w : PoissonIIDMarks ((E⊕V)×ℝ),∀ z : (E⊕V)×ℝ,
      (∃ j : Fin w.1,w.2 j=z) ↔ z.2∈orderedFKDecodedTimes orderedFKAmbientIsDeath C (f z.1) := by
  let T := (Finset.univ : Finset (E⊕V)).biUnion
    (fun u=>(hC.finite (f u)).toFinset.image (Prod.mk u))
  have hT (z : (E⊕V)×ℝ) : z∈T ↔ z.2∈orderedFKDecodedTimes orderedFKAmbientIsDeath C (f z.1) := by
    unfold T
    constructor
    · intro hz
      obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hu
      subst z
      exact (hC.finite (f u)).mem_toFinset.mp ht
    · intro hz
      exact Finset.mem_biUnion.mpr ⟨z.1,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨z.2,(hC.finite (f z.1)).mem_toFinset.mpr hz,Prod.eta _⟩⟩
  let e := Fintype.equivFin ↥T
  let w : PoissonIIDMarks ((E⊕V)×ℝ) := ⟨Fintype.card ↥T,fun j=>(e.symm j).val⟩
  refine ⟨w,fun z=>?_⟩
  constructor
  · rintro ⟨j,rfl⟩
    exact (hT _).1 (e.symm j).property
  · intro hz
    refine ⟨e ⟨z,(hT z).2 hz⟩,?_⟩
    change (e.symm (e ⟨z,(hT z).2 hz⟩)).val=z
    rw [Equiv.symm_apply_apply]

theorem orderedFKWindowDecodedSample_code_eq
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C) (f : E⊕V→OrderedFKAmbientTag)
    (hf : ∀ u,orderedFKAmbientIsDeath (f u)=orderedFKTagIsDeath u)
    (w : PoissonIIDMarks ((E⊕V)×ℝ))
    (hw : ∀ z : (E⊕V)×ℝ,(∃ j : Fin w.1,w.2 j=z) ↔
      z.2∈orderedFKDecodedTimes orderedFKAmbientIsDeath C (f z.1)) :
    orderedFKDyadicRestrict f C=orderedFKDyadicOpenCode id orderedFKTagIsDeath w := by
  funext z
  rcases z with ⟨u,n,i⟩
  have hmark : orderedFKMarkOccupies id w (u,n,i) ↔
      ∃ t : ℝ,t∈orderedFKDecodedTimes orderedFKAmbientIsDeath C (f u)∧t∈orderedFKDyadicCell n i := by
    unfold orderedFKMarkOccupies
    constructor
    · rintro ⟨j,hj,hT⟩
      refine ⟨(w.2 j).2,(hw (u,(w.2 j).2)).1 ⟨j,?_⟩,hT⟩
      exact Prod.ext hj rfl
    · rintro ⟨t,ht,hT⟩
      obtain ⟨j,hj⟩ := (hw (u,t)).2 ht
      exact ⟨j,congrArg Prod.fst hj,congrArg Prod.snd hj ▸ hT⟩
  have H (h : i<2^n) : (C (f u,n,i)= !(orderedFKTagIsDeath u)) ↔
      orderedFKMarkOccupies id w (u,n,i) := by
    rw [←hf]
    exact (hC.readout (f u) n i h).trans hmark.symm
  change C (f u,n,i)=_
  by_cases hi : i<2^n
  · have h := H hi
    by_cases hM : orderedFKMarkOccupies id w (u,n,i)
    · have hc := h.mpr hM
      cases hd : orderedFKTagIsDeath u <;> simp [orderedFKDyadicOpenCode,hM,hd] at hc ⊢ <;> exact hc
    · have hc := mt h.mp hM
      cases hd : orderedFKTagIsDeath u <;>
        cases hb : C (f u,n,i) <;> simp [orderedFKDyadicOpenCode,hM,hd,hb] at hc ⊢
  · have hn : ¬orderedFKMarkOccupies id w (u,n,i) := by
      rw [hmark]
      rintro ⟨t,ht,hI⟩
      have hu := orderedFKDecodedTime_mem_unit ht
      have hL : (1:ℝ)≤(i:ℝ)/(2:ℝ)^n := by
        apply (le_div_iff₀ (by positivity)).2
        rw [one_mul]
        exact_mod_cast (le_of_not_gt hi)
      exact (not_lt_of_ge (hL.trans hI.1)) hu.2
    rw [hC.zeroPad (f u) n i (le_of_not_gt hi),hf]
    cases hd : orderedFKTagIsDeath u <;> simp [orderedFKDyadicOpenCode,hn,hd]

theorem orderedFKWindowJoint_eventual_supported_sample
    (s t : E→V) (w : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ)
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) :
    orderedFKWindowJoint_eventual s t Q S A (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) ↔
      orderedFKWindowJoint_circle s t Q S A w := by
  have hmesh : Tendsto orderedFKDyadicMeshSize atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    have h : n<2^n := n.lt_two_pow_self
    unfold orderedFKDyadicMeshSize
    omega
  have h := hmesh.eventually (orderedFKWindowJoint_stable_under_supported_marks s t w Q hW hQ S A)
  have he : ∀ᶠ n in atTop,
      orderedFKWindowJoint_dyadic s t Q S A (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) n ↔
        orderedFKWindowJoint_circle s t Q S A w := by
    filter_upwards [h] with n hn
    unfold orderedFKWindowJoint_dyadic
    rw [orderedFKDyadicCodeMeshOpen_physical w hW]
    exact hn
  constructor
  · intro hc
    obtain ⟨n,hEq,hn⟩ := (he.and hc).exists
    exact hEq.mp hn
  · intro hc
    exact he.mono (fun _ h=>h.mpr hc)

theorem orderedFKWindowJoint_dyadic_eq_eventual_on_goodMesh
    (s t : E→V) (Q : Finset ℝ)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C) (f : E⊕V→OrderedFKAmbientTag)
    (hf : ∀ u,orderedFKAmbientIsDeath (f u)=orderedFKTagIsDeath u)
    (n : ℕ)
    (hQuerySep : Set.InjOn (halfOpenCircleCell (orderedFKDyadicMeshSize n)) (Q:Set ℝ))
    (hQueryLast : ∀ q∈Q,halfOpenCircleCell (orderedFKDyadicMeshSize n) q<Fin.last (orderedFKDyadicMeshSize n))
    (hGood : C∉orderedFKWindowBadMesh orderedFKAmbientIsDeath
        (orderedFKWindowTagSet f) (orderedFKWindowQueryCells Q n) n)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) :
    orderedFKWindowJoint_dyadic s t Q S A (orderedFKDyadicRestrict f C) n ↔
      orderedFKWindowJoint_eventual s t Q S A (orderedFKDyadicRestrict f C) := by
  obtain ⟨w,hw⟩ := orderedFKWindowDecodedSample_exists C hC f
  have hD (j : Fin w.1) : (w.2 j).2∈orderedFKDecodedTimes orderedFKAmbientIsDeath C (f (w.2 j).1) :=
    (hw (w.2 j)).1 ⟨j,rfl⟩
  have hW (j : Fin w.1) : (w.2 j).2∈Set.Ico (0:ℝ) 1 := orderedFKDecodedTime_mem_unit (hD j)
  rw [orderedFKWindowDecodedSample_code_eq C hC f hf w hw]
  obtain ⟨hord,hlast⟩ := orderedFKWindowGoodMesh_phase_data f orderedFKAmbientIsDeath C w Q n
    hW hQ hD hQuerySep hQueryLast hGood
  exact (orderedFKWindowJoint_dyadic_eq_at_goodMesh s t w Q n hW hQ hord hlast S A).trans
    (orderedFKWindowJoint_eventual_supported_sample s t w Q hW hQ S A).symm

end TFIMCKG
