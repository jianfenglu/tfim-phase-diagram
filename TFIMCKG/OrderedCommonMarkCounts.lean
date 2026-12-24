module

public import TFIMCKG.OrderedCommonMarks
public import TFIMCKG.OrderedMarkAllocation

/-! Exact independent cell counts from the common Poisson/IID sample.
The partition may be any finite measurable partition, so all time
meshes are projections of the same sample space. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal

variable {A I : Type*} [MeasurableSpace A] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem markAllocation_sum (n : ℕ) (a : Fin n → I) : ∑ i, markAllocationCounts n a i = n := by
  classical
  have h := Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) a (fun _ => (1:ℕ))
  simpa [markAllocationCounts] using h

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem markAllocation_prod (n : ℕ) (a : Fin n → I) (f : I → ℝ) :
    (∏ j, f (a j)) = ∏ i, f i ^ markAllocationCounts n a i := by
  classical
  have h := Finset.prod_fiberwise' (Finset.univ : Finset (Fin n)) a f
  simpa [markAllocationCounts] using h.symm

private theorem productCellCounts_mass (μ : Measure A) [IsProbabilityMeasure μ] (cell : A → I)
    (hc : Measurable cell) (p : I → ℝ≥0) (hp : ∀ i, (μ.map cell).real {i} = (p i : ℝ))
    (n : ℕ) (d : I → ℕ) :
    (Measure.pi (fun _ : Fin n => μ)).real
        {v : Fin n → A | markAllocationCounts n (cell ∘ v) = d} =
      if ∑ i, d i = n then (Nat.multinomial Finset.univ d : ℝ) * ∏ i, (p i : ℝ)^(d i) else 0 := by
  classical
  by_cases hs : ∑ i, d i = n
  · rw [ite_eq_left hs]
    let V := Measure.pi (fun _ : Fin n => μ)
    let w := Measure.pi (fun _ : Fin n => μ.map cell)
    let c := fun v : Fin n → A => cell ∘ v
    let s := {u : Fin n → I | markAllocationCounts n u = d}
    have cMeas : Measurable c := Measurable.of_eval (fun j => hc.comp (measurable_pi_apply j))
    let _ : IsProbabilityMeasure (μ.map cell) := ⟨by
      rw [Measure.map_apply hc MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
    have hmap : V.map c = w := Measure.pi_map_pi (fun _ => hc.aemeasurable)
    have hsMeas : MeasurableSet s := Set.Countable.measurableSet (Set.to_countable _)
    change V.real (c ⁻¹' s) = _
    rw [← show (V.map c).real s = V.real (c ⁻¹' s) by
      rw [measureReal_def,measureReal_def,Measure.map_apply cMeas hsMeas], hmap]
    let S := {u : Fin n → I // markAllocationCounts n u = d}
    have he : s = ⋃ u : S, ({u.val} : Set (Fin n → I)) := by
      ext u
      simp [s,S]
    rw [he,measureReal_iUnion_fintype]
    · have hconst (u : S) : w.real {u.val} = ∏ i, (p i : ℝ)^(d i) := by
        unfold w
        rw [measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
        simp_rw [← measureReal_def,hp]
        rw [markAllocation_prod n u.val (fun i => (p i:ℝ))]
        exact congrArg (fun m : I → ℕ => ∏ i, (p i : ℝ)^(m i)) u.2
      simp_rw [hconst,Finset.sum_const,nsmul_eq_mul]
      congr 1
      have hS : Fintype.card S = (Finset.univ.filter fun a : Fin n → I => markAllocationCounts n a = d).card := by
        apply Fintype.card_of_subtype
        intro a
        simp
      change (Fintype.card S : ℝ) = _
      exact_mod_cast hS.trans (markAllocation_card n d hs)
    · intro x y hxy
      apply Set.disjoint_singleton.mpr
      exact fun h => hxy (Subtype.ext h)
    · exact fun _ => measurableSet_singleton _
  · rw [ite_eq_right hs,show {v : Fin n → A | markAllocationCounts n (cell ∘ v) = d} = ∅ by
      ext v
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      intro hv
      have h := markAllocation_sum n (cell ∘ v)
      exact hs (hv ▸ h)]
    simp

/-- Finite-partition Poisson law of the common space, not a new
independent sample at each resolution. Thus in particular every
time mesh has the correct independent product of count laws. -/
theorem poissonIIDMarkCounts_hasLaw (rate : ℝ≥0) (μ : Measure A) [IsProbabilityMeasure μ]
    (cell : A → I) (hc : Measurable cell) (p : I → ℝ≥0) (hpsum : ∑ i, p i = 1)
    (hp : ∀ i, (μ.map cell).real {i} = (p i : ℝ)) :
    HasLaw (fun z : PoissonIIDMarks A => markAllocationCounts z.1 (cell ∘ z.2))
      (Measure.pi (fun i => poissonMeasure (rate * p i))) (poissonIIDMarkLaw rate μ) := by
  classical
  let f := fun z : PoissonIIDMarks A => markAllocationCounts z.1 (cell ∘ z.2)
  have hfm : Measurable f := by
    apply (measurable_markList_iff f).mpr
    intro n
    exact (measurable_of_countable (markAllocationCounts n)).comp
      (Measurable.of_eval (fun j => hc.comp (measurable_pi_apply j)))
  refine ⟨hfm.aemeasurable,?_⟩
  apply Measure.ext_of_singleton
  intro d
  let n0 : ℕ := ∑ i, d i
  let s : Set (PoissonIIDMarks A) := f ⁻¹' {d}
  have hs : MeasurableSet s := hfm (measurableSet_singleton _)
  rw [Measure.map_apply hfm (measurableSet_singleton d)]
  change poissonIIDMarkLaw rate μ s = _
  rw [poissonIIDMarkLaw,Measure.sum_apply _ hs]
  have hbranch (n : ℕ) :
      (Measure.map (Sigma.mk n) (Measure.pi (fun _ : Fin n => μ))) s =
        (Measure.pi (fun _ : Fin n => μ)) {v : Fin n → A | markAllocationCounts n (cell ∘ v) = d} := by
    rw [Measure.map_apply (measurable_markList_insert n) hs]
    rfl
  have hzero (n : ℕ) (hn : n ≠ n0) :
      (poissonMeasure rate {n} • Measure.map (Sigma.mk n) (Measure.pi fun _ : Fin n => μ)) s = 0 := by
    rw [Measure.smul_apply,hbranch]
    have he : {v : Fin n → A | markAllocationCounts n (cell ∘ v) = d} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      intro hv
      have h := markAllocation_sum n (cell ∘ v)
      exact hn (by simpa [n0,hv] using h.symm)
    simp [he]
  rw [tsum_eq_single n0 hzero,Measure.smul_apply,hbranch,Measure.pi_singleton]
  -- Every measure here is a probability measure, so comparing real masses
  -- is exact and no exceptional infinity case can occur.
  have hfin₀ : (poissonMeasure rate {n0} •
      (Measure.pi fun _ : Fin n0 => μ) {v : Fin n0 → A | markAllocationCounts n0 (cell ∘ v) = d}) ≠ ⊤ := by
    apply ENNReal.mul_ne_top <;> exact measure_ne_top _ _
  have hfin₁ : (∏ i, poissonMeasure (rate * p i) {d i}) ≠ ⊤ :=
    ENNReal.prod_ne_top (fun i _ => measure_ne_top _ _)
  apply (ENNReal.toReal_eq_toReal_iff _ _).mp ?_ |>.resolve_right
    (fun h => h.elim (fun h => hfin₁ h.2) (fun h => hfin₀ h.1))
  rw [smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_prod,← measureReal_def,← measureReal_def,
    productCellCounts_mass μ cell hc p hp n0 d,ite_eq_left rfl]
  exact (poissonProductMass_split rate p hpsum d).symm

end TFIMCKG
