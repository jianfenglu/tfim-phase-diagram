module
public import TFIMCKG.DisorderedSpinMonotoneCoupling
public import TFIMCKG.CriticalDSSBoundary
/-! Positive coupling and ordered longitudinal fields give the actual
monotone heat-bath coupling of the finite Ising Gibbs laws. The proof
keeps parallel edges and possible loops, as occur at small Trotter meshes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def disorderedIsingWeight (src dst : E→V) (J : E→ℝ) (h : V→ℝ) (s : SpinConfig V) : ℝ :=
  fkSpinWeight src dst J s * Real.exp (∑ x,h x*spin (s x))

theorem disorderedIsingWeight_pos (src dst : E→V) (J : E→ℝ) (h : V→ℝ) (s : SpinConfig V) :
    0<disorderedIsingWeight src dst J h s := by
  unfold disorderedIsingWeight fkSpinWeight
  exact mul_pos (Finset.prod_pos (fun _ _=>Real.exp_pos _)) (Real.exp_pos _)

def disorderedIsingLocalField (src dst : E→V) (J : E→ℝ) (h : V→ℝ) (i : V)
    (s : SpinConfig V) : ℝ :=
  h i + ∑ e, if src e=i ∧ dst e≠i then J e*spin (s (dst e))
    else if dst e=i ∧ src e≠i then J e*spin (s (src e)) else 0

private theorem disorderedIsing_update_energy (src dst : E→V) (J : E→ℝ) (h : V→ℝ)
    (i : V) (s : SpinConfig V) :
    let D (r : SpinConfig V) :=
      (∑ e,J e*spin (r (src e))*spin (r (dst e))) + ∑ x,h x*spin (r x)
    D (Function.update s i true)-D (Function.update s i false)=
      2*disorderedIsingLocalField src dst J h i s := by
  intro D
  have hJsum :
      (∑ e,J e*spin (Function.update s i true (src e))*spin (Function.update s i true (dst e))) -
      (∑ e,J e*spin (Function.update s i false (src e))*spin (Function.update s i false (dst e))) =
      2*∑ e, if src e=i ∧ dst e≠i then J e*spin (s (dst e))
        else if dst e=i ∧ src e≠i then J e*spin (s (src e)) else 0 := by
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : src e=i <;> by_cases hd : dst e=i <;>
      simp [he,hd,Function.update_of_ne,show spin true=1 by rfl,show spin false= -1 by rfl] <;> ring
  have hhsum :
      (∑ x,h x*spin (Function.update s i true x)) -
      (∑ x,h x*spin (Function.update s i false x)) =2*h i := by
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp [spin];ring
    · intro x _ hx
      simp [Function.update_of_ne hx]
    · simp
  unfold D disorderedIsingLocalField
  linarith only [hJsum,hhsum]

theorem disorderedIsingConditional_eq (src dst : E→V) (J : E→ℝ) (h : V→ℝ)
    (i : V) (s : SpinConfig V) :
    disorderedSpinConditional (disorderedIsingWeight src dst J h) i s =
      (1+Real.exp (-2*disorderedIsingLocalField src dst J h i s))⁻¹ := by
  let D (r : SpinConfig V) :=
    (∑ e,J e*spin (r (src e))*spin (r (dst e))) + ∑ x,h x*spin (r x)
  let a := D (Function.update s i true)
  let b := D (Function.update s i false)
  have hD (r : SpinConfig V) : disorderedIsingWeight src dst J h r=Real.exp (D r) := by
    unfold D disorderedIsingWeight fkSpinWeight
    rw [←Real.exp_sum,←Real.exp_add]
  unfold disorderedSpinConditional
  rw [hD,hD]
  change Real.exp a/(Real.exp a+Real.exp b)=_
  have he : -2*disorderedIsingLocalField src dst J h i s=b-a := by
    have hh := disorderedIsing_update_energy src dst J h i s
    change a-b=2*disorderedIsingLocalField src dst J h i s at hh
    linarith only [hh]
  have ha := Real.exp_pos a
  have hb := Real.exp_pos b
  rw [he,Real.exp_sub]
  field_simp [ha.ne', (add_pos ha hb).ne']

private theorem disorderedIsing_spin_mono {s t : SpinConfig V} (h : disorderedSpinOrdered s t) (i : V) :
    spin (s i)≤spin (t i) := by
  have hh := h i
  cases hs : s i <;> cases ht : t i <;> simp_all [spin]

theorem disorderedIsingConditional_le (src dst : E→V) (J : E→ℝ) (h k : V→ℝ)
    (hJ : ∀ e,0≤J e) (hh : ∀ x,h x≤k x) (i : V) {s t : SpinConfig V}
    (hst : disorderedSpinOrdered s t) :
    disorderedSpinConditional (disorderedIsingWeight src dst J h) i s ≤
      disorderedSpinConditional (disorderedIsingWeight src dst J k) i t := by
  have hLoc : disorderedIsingLocalField src dst J h i s≤disorderedIsingLocalField src dst J k i t := by
    unfold disorderedIsingLocalField
    apply add_le_add (hh i)
    apply Finset.sum_le_sum
    intro e _
    split_ifs <;> first
    | exact mul_le_mul_of_nonneg_left (disorderedIsing_spin_mono hst _) (hJ e)
    | exact le_rfl
  rw [disorderedIsingConditional_eq,disorderedIsingConditional_eq]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith only [hLoc]))

/-- The pin patterns are external inhomogeneous fields at this stage;
the next module identifies their literal crossing-bond field in a mesh. -/
theorem disorderedIsing_monotone_coupling [Nonempty V] (src dst : E→V) (J : E→ℝ) (h k : V→ℝ)
    (hJ : ∀ e,0≤J e) (hh : ∀ x,h x≤k x) :
    ∃ π : DisorderedSpinPair V→ℝ, disorderedFiniteLaw π ∧
      disorderedFiniteMarginal π (fun z=>z.1.1)=disorderedSpinNormalized (disorderedIsingWeight src dst J h) ∧
      disorderedFiniteMarginal π (fun z=>z.1.2)=disorderedSpinNormalized (disorderedIsingWeight src dst J k) :=
  disorderedSpin_monotone_coupling _ _ (disorderedIsingWeight_pos src dst J h) (disorderedIsingWeight_pos src dst J k)
    (fun i _ _ hst=>disorderedIsingConditional_le src dst J h k hJ hh i hst)

end TFIMCKG
