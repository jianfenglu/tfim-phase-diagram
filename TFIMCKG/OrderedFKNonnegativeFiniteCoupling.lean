module
public import TFIMCKG.OrderedFKMonotoneFiniteCoupling

/-! Vanishing positive shift keeps the exact finite law on the padded
graph as soon as edges may be disabled. Compactness is only finite
dimensional here, and the joint carrier stays ordered. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]

def orderedFKCouplingPositiveShift (J : E→ℝ) (n : ℕ) : E→ℝ :=
  fun e=>J e+((n:ℝ)+1)⁻¹

theorem orderedFKBondMarginal_shift_tendsto
    (s d : E→V) (J : E→ℝ) (a : E→Bool) :
    Tendsto (fun n=>fkFreeBondMarginal s d (orderedFKCouplingPositiveShift J n) a)
      atTop (𝓝 (fkFreeBondMarginal s d J a)) := by
  have hinv : Tendsto (fun n : ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  unfold fkFreeBondMarginal
  simp_rw [fkFreeBondWeight_eq_two_pow_clusters]
  apply tendsto_const_nhds.mul
  unfold fkBondWeight
  refine tendsto_finsetProd _ fun e _=>?_
  have hx : Tendsto (fun n : ℕ=>Real.exp (-2*(orderedFKCouplingPositiveShift J n e))) atTop
      (𝓝 (Real.exp (-2*J e))) := by
    simpa [Function.comp_def,orderedFKCouplingPositiveShift] using
      Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x:=J e)).add hinv |>.const_mul (-2))
  by_cases he : a e
  · simpa only [ite_eq_left he] using (tendsto_const_nhds (x:=(1:ℝ))).sub hx
  · simpa only [ite_eq_right he] using hx

theorem orderedFKNormalized_shift_tendsto
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e) (a : E→Bool) :
    Tendsto (fun n=>disorderedSpinNormalized (fkFreeBondMarginal s d (orderedFKCouplingPositiveShift J n)) a)
      atTop (𝓝 (disorderedSpinNormalized (fkFreeBondMarginal s d J) a)) := by
  unfold disorderedSpinNormalized
  have he : (∑ t : SpinConfig E,fkFreeBondMarginal s d J t)=fkFreePartition s d J := by
    unfold fkFreePartition
    apply Finset.sum_congr (by ext x; simp)
    intro x _
    rfl
  exact (orderedFKBondMarginal_shift_tendsto s d J a).div
    (tendsto_finsetSum _ (fun t _=>orderedFKBondMarginal_shift_tendsto s d J t))
    (he.symm ▸ (fkFreePartition_pos s d J hJ).ne')

theorem orderedFKFinite_nonnegative_monotone_coupling
    (s d : E→V) (J K : E→ℝ) (hJ : ∀ e,0≤J e) (hJK : J≤K) :
    ∃ π : DisorderedSpinPair E→ℝ,disorderedFiniteLaw π ∧
      disorderedFiniteMarginal π (fun z=>z.1.1)=disorderedSpinNormalized (fkFreeBondMarginal s d J) ∧
      disorderedFiniteMarginal π (fun z=>z.1.2)=disorderedSpinNormalized (fkFreeBondMarginal s d K) := by
  have hK (e : E) := (hJ e).trans (hJK e)
  have hs (U : E→ℝ) (hU : ∀ e,0≤U e) (n : ℕ) (e : E) :
      0<orderedFKCouplingPositiveShift U n e := by
    exact add_pos_of_nonneg_of_pos (hU e) (by positivity)
  have h (n : ℕ) := orderedFKFinite_monotone_coupling s d
    (orderedFKCouplingPositiveShift J n) (orderedFKCouplingPositiveShift K n)
    (hs J hJ n) (hs K hK n) (fun e=>by
      unfold orderedFKCouplingPositiveShift
      exact add_le_add (hJK e) le_rfl)
  let f (n : ℕ) : DisorderedSpinPair E→ℝ := Classical.choose (h n)
  have hf (n : ℕ) := Classical.choose_spec (h n)
  have hSimplex (n : ℕ) : f n∈stdSimplex ℝ (DisorderedSpinPair E) := (hf n).1
  obtain ⟨p,hp,φ,hφ,hlim⟩ := (isCompact_stdSimplex ℝ (DisorderedSpinPair E)).tendsto_subseq hSimplex
  have hpair (F : DisorderedSpinPair E→(E→Bool)) (U : E→ℝ) (hU : ∀ e,0≤U e)
      (hReg : ∀ n,disorderedFiniteMarginal (f n) F=
        disorderedSpinNormalized (fkFreeBondMarginal s d (orderedFKCouplingPositiveShift U n))) :
      disorderedFiniteMarginal p F=disorderedSpinNormalized (fkFreeBondMarginal s d U) := by
    funext ω
    have hC : Continuous (fun q : DisorderedSpinPair E→ℝ=>disorderedFiniteMarginal q F ω) := by
      unfold disorderedFiniteMarginal
      refine continuous_finset_sum _ (fun i _=>?_)
      by_cases h : F i=ω
      · simpa only [ite_eq_left h] using (continuous_apply i : Continuous (fun q : DisorderedSpinPair E→ℝ=>q i))
      · simpa only [ite_eq_right h] using (continuous_const : Continuous (fun _ : DisorderedSpinPair E→ℝ=>(0:ℝ)))
    have hF := hC.continuousAt.tendsto.comp hlim
    have hEq (n : ℕ) : disorderedFiniteMarginal (f (φ n)) F ω=
        disorderedSpinNormalized (fkFreeBondMarginal s d (orderedFKCouplingPositiveShift U (φ n))) ω :=
      congrFun (hReg (φ n)) ω
    change Tendsto (fun n=>disorderedFiniteMarginal (f (φ n)) F ω) atTop _ at hF
    simp_rw [hEq] at hF
    exact tendsto_nhds_unique hF ((orderedFKNormalized_shift_tendsto s d U hU ω).comp hφ.tendsto_atTop)
  exact ⟨p,hp,hpair _ J hJ (fun n=>(hf n).2.1),hpair _ K hK (fun n=>(hf n).2.2)⟩

end TFIMCKG
