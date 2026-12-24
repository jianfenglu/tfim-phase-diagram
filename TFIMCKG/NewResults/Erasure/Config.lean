module

public import TFIMCKG.NewResults.Erasure.Prefix
public import TFIMCKG.NewResults.Erasure.Twirl

/-! The true-marginal average on the original configurations. The double
sum representation makes the change of prefix in L5801 transparent. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replace exactly the coordinates of S by the first configuration. -/
def prefixPaste (S : Finset ι) (x y : SpinConfig ι) : SpinConfig ι :=
  fun i => if i ∈ S then x i else y i

/-- T_S in the original register. The other coordinate of the density
is traced out with the ordinary, unnormalized partial trace. -/
def spinPrefix (S : Finset ι) (σ F : SpinCutMatrix ι) : SpinCutMatrix ι :=
  Matrix.of fun y x => if (∀ i ∈ S, y i = x i) then
    ∑ u, ∑ v, if (∀ i ∈ Sᶜ, u i = v i) then σ u v *
      F (prefixPaste S v y) (prefixPaste S u x) else 0 else 0

theorem spinPrefix_empty (σ F : SpinCutMatrix ι) (hσ : σ.trace = 1) :
    spinPrefix ∅ σ F = F := by
  ext y x
  have hp (u v : SpinConfig ι) : prefixPaste ∅ u v = v := by funext i; simp [prefixPaste]
  simp [spinPrefix, hp, ← funext_iff, ← Finset.sum_mul]
  change σ.trace * F y x = _
  rw [hσ, one_mul]

theorem spinPrefix_univ (σ F : SpinCutMatrix ι) :
    spinPrefix Finset.univ σ F = (σ*F).trace • (1 : SpinCutMatrix ι) := by
  ext y x
  have hp (u v : SpinConfig ι) : prefixPaste Finset.univ u v = u := by funext i; simp [prefixPaste]
  simp [spinPrefix, hp, ← funext_iff, Matrix.one_apply, Matrix.trace, Matrix.mul_apply,
    mul_ite]

theorem spinPrefix_sub (S : Finset ι) (σ F G : SpinCutMatrix ι) :
    spinPrefix S σ (F-G) = spinPrefix S σ F - spinPrefix S σ G := by
  ext y x
  by_cases h : ∀ i ∈ S, y i = x i
  · simp only [spinPrefix, Matrix.of_apply, Matrix.sub_apply, mul_sub]
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split <;> simp
  · simp [spinPrefix, h]

omit [Fintype ι] in
private theorem spinPrefix_inside (S : Finset ι) (y x : SpinConfig ι) :
    (∀ i ∈ S, y i = x i) ↔ (spinRegisterSplit S y).1 = (spinRegisterSplit S x).1 := by
  rw [funext_iff]
  exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i, hi⟩⟩

private theorem spinPrefix_outside (S : Finset ι) (y x : SpinConfig ι) :
    (∀ i ∈ Sᶜ, y i = x i) ↔ (spinRegisterSplit S y).2 = (spinRegisterSplit S x).2 := by
  rw [funext_iff]
  exact ⟨fun h i => h i (Finset.mem_compl.mpr i.property),
    fun h i hi => h ⟨i, Finset.mem_compl.mp hi⟩⟩

omit [Fintype ι] in
theorem spinRegisterSplit_prefixPaste (S : Finset ι) (x y : SpinConfig ι) :
    spinRegisterSplit S (prefixPaste S x y) = ((spinRegisterSplit S x).1, (spinRegisterSplit S y).2) := by
  apply Prod.ext
  · funext i
    exact ite_eq_left i.property
  · funext i
    exact ite_eq_right i.property

/-- In split coordinates, the coordinate formula is exactly the partial
trace against the true marginal on S. -/
theorem spinPrefix_split (S : Finset ι) (σ F : SpinCutMatrix ι) :
    let e := spinRegisterSplit S
    exteriorRegisterReindex e (spinPrefix S σ F) =
      prefixProjection (exteriorRegisterReindex (e.trans (Equiv.prodComm _ _)) σ)
        (exteriorRegisterReindex e F) := by
  intro e
  ext ⟨i,a⟩ ⟨j,b⟩
  have hp (x y : SpinConfig S × SpinConfig (SpinOutside S)) :
      prefixPaste S (e.symm x) (e.symm y) = e.symm (x.1, y.2) := by
    apply e.injective
    unfold e
    rw [spinRegisterSplit_prefixPaste]
    simp
  rw [exteriorRegisterReindex_apply, spinPrefix, Matrix.of_apply,
    prefixProjection, Matrix.kronecker_apply, Matrix.one_apply]
  simp_rw [spinPrefix_inside S, spinPrefix_outside S]
  change (if (e (e.symm (i,a))).1 = (e (e.symm (j,b))).1 then _ else _) = _
  rw [e.apply_symm_apply, e.apply_symm_apply]
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, prefixMean_apply]
    rw [← e.symm.sum_comp]
    simp_rw [Fintype.sum_prod_type, ← e.symm.sum_comp]
    simp only [show spinRegisterSplit S = e from rfl, e.apply_symm_apply, Fintype.sum_prod_type, hp,
      exteriorPartialTrace_entries, exteriorRegisterReindex_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    rfl
  · rw [ite_eq_right hij, ite_eq_right hij, zero_mul]

variable {L : ℕ}

private theorem pauliSiteAverage_paste (S : Finset (Site L)) (i : Site L) (hi : i ∉ S)
    (F : SpinCutMatrix (Site L)) (u v y x : SpinConfig (Site L))
    (hu : u i = v i) (hy : y i = x i) :
    pauliSiteAverage i F (prefixPaste (insert i S) v y) (prefixPaste (insert i S) u x) =
      pauliSiteAverage i F (prefixPaste S v y) (prefixPaste S u x) := by
  have hadd (w z : SpinConfig (Site L)) :
      prefixPaste (insert i S) w z =
        if w i = z i then prefixPaste S w z else flip i (prefixPaste S w z) := by
    funext j
    by_cases he : j=i
    · subst j
      split
      · simp [prefixPaste, *]
      · rw [flip_apply_same]
        simp [prefixPaste, hi]
        cases hw : w i <;> cases hz : z i <;> simp_all
    · split
      · simp [prefixPaste, he]
      · rw [flip_apply_ne he]
        simp [prefixPaste, he]
  rw [pauliSiteAverage_apply, pauliSiteAverage_apply,
    ite_eq_left (by simp [prefixPaste, hu]), ite_eq_left (by simp [prefixPaste, hy, hi]),
    hadd, hadd, hu, hy]
  split
  · rfl
  · rw [flip_flip, flip_flip, add_comm]

/-- The newly averaged site has no effect after its Pauli twirl, even
when the Gibbs density is correlated across the prefix boundary. -/
theorem spinPrefix_insert_pauliSiteAverage (S : Finset (Site L)) (i : Site L)
    (hi : i ∉ S) (σ F : SpinCutMatrix (Site L)) :
    spinPrefix (insert i S) σ (pauliSiteAverage i F) =
      spinPrefix S σ (pauliSiteAverage i F) := by
  ext y x
  simp only [spinPrefix, Matrix.of_apply]
  by_cases h : ∀ a ∈ S, y a = x a
  · rw [ite_eq_left h]
    by_cases hy : y i = x i
    · rw [ite_eq_left (by simpa only [Finset.forall_mem_insert] using And.intro hy h)]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : u i = v i
      · have he : (∀ a ∈ (insert i S)ᶜ, u a = v a) ↔ (∀ a ∈ Sᶜ, u a = v a) := by
          simp only [Finset.mem_compl, Finset.mem_insert]
          grind
        simp only [he, pauliSiteAverage_paste S i hi F u v y x hu hy]
      · have hv : ¬∀ a ∈ Sᶜ, u a = v a := fun ha => hu (ha i (Finset.mem_compl.mpr hi))
        rw [ite_eq_right hv]
        split
        · rw [pauliSiteAverage_apply, ite_eq_right (by simp [prefixPaste, Ne.symm hu]), mul_zero]
        · rfl
    · rw [ite_eq_right (fun ha => hy (ha i (Finset.mem_insert_self _ _)))]
      simp [pauliSiteAverage_apply, prefixPaste, hi, hy]
  · have h' : ¬∀ a ∈ insert i S, y a = x a :=
      fun ha => h fun a ha' => ha a (Finset.mem_insert_of_mem ha')
    rw [ite_eq_right h, ite_eq_right h']

end TFIMCKG
