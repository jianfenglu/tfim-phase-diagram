module
public import TFIMCKG.FiniteFKAssociation

/-! Exact finite-energy lower bound for opening a physical bond. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Classical BigOperators
variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in
/-- An extra open edge imposes at most one linear equality on the
cluster-constant functions. -/
theorem fkClusterCount_open_ge {src dst : E → V} (a : E → Bool) (e : E) :
    Fintype.card (Quotient (fkClusterSetoid src dst a)) ≤
      Fintype.card (Quotient (fkClusterSetoid src dst (Function.update a e true))) + 1 := by
  let S := fkConstantSpace src dst a
  let T := fkConstantSpace src dst (Function.update a e true)
  let f : S →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.val (src e) - x.val (dst e)
      map_add' := fun x y => by
        change (x.val (src e) + y.val (src e)) - (x.val (dst e) + y.val (dst e)) =
          (x.val (src e) - x.val (dst e)) + (y.val (src e) - y.val (dst e))
        ring
      map_smul' := fun c x => by change c * x.val (src e) - c * x.val (dst e) = c * _; ring }
  have hTS : T ≤ S := by
    intro x hx j hj
    apply hx j
    by_cases h : j = e
    · subst j
      simp
    · simpa only [Function.update_of_ne h] using hj
  let A : T →ₗ[ℝ] S := Submodule.inclusion hTS
  have hRange : LinearMap.range A = f.ker := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      rw [LinearMap.mem_ker]
      change y.val (src e) - y.val (dst e) = 0
      exact sub_eq_zero.mpr (y.property e (by simp))
    · intro hx
      have he : x.val (src e) = x.val (dst e) := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
      have ht : x.val ∈ T := by
        intro j hj
        by_cases h : j = e
        · subst j; exact he
        · exact x.property j (by simpa only [Function.update_of_ne h] using hj)
      exact ⟨⟨x.val, ht⟩, Subtype.ext rfl⟩
  have hker : Module.finrank ℝ f.ker = Module.finrank ℝ T := by
    rw [← hRange, LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hTS)]
  have hdim := f.finrank_range_add_finrank_ker
  have hr : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    have h := Submodule.finrank_mono (le_top : LinearMap.range f ≤ ⊤)
    simpa only [finrank_top, CommSemiring.finrank_self] using h
  rw [← fkConstantSpace_finrank, ← fkConstantSpace_finrank]
  change Module.finrank ℝ S ≤ Module.finrank ℝ T + 1
  rw [hker] at hdim
  omega

private theorem fkBondWeight_open_product (J : E → ℝ) (a : E → Bool) (e : E) (ha : a e = false) :
    Real.exp (-2 * J e) * fkBondWeight J (Function.update a e true) =
      (1 - Real.exp (-2 * J e)) * fkBondWeight J a := by
  unfold fkBondWeight
  let P (j : E) := if a j then 1 - Real.exp (-2 * J j) else Real.exp (-2 * J j)
  let R (j : E) := if Function.update a e true j then 1 - Real.exp (-2 * J j) else Real.exp (-2 * J j)
  change Real.exp (-2 * J e) * (∏ j, R j) = (1 - Real.exp (-2 * J e)) * (∏ j, P j)
  have h : ∏ j ∈ (Finset.univ : Finset E).erase e, R j =
      ∏ j ∈ (Finset.univ : Finset E).erase e, P j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [P, R, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ e), h]
  simp [P, R, ha]
  ring

/-- Unnormalized cross-multiplied one-bond finite energy bound,
even when some bonds have exactly zero opening probability. -/
theorem fkFreeBondMarginal_open_ge
    (src dst : E → V) (J : E → ℝ) (hJ : ∀ j, 0 ≤ J j)
    (a : E → Bool) (e : E) (ha : a e = false) :
    (1 - Real.exp (-2 * J e)) * fkFreeBondMarginal src dst J a ≤
      2 * Real.exp (-2 * J e) * fkFreeBondMarginal src dst J (Function.update a e true) := by
  unfold fkFreeBondMarginal
  simp_rw [fkFreeBondWeight_eq_two_pow_clusters]
  let t := Real.exp (-2 * J e)
  let R := fkBondWeight J (Function.update a e true)
  let P := fkBondWeight J a
  let k := Fintype.card (Quotient (fkClusterSetoid src dst a))
  let ℓ := Fintype.card (Quotient (fkClusterSetoid src dst (Function.update a e true)))
  change (1-t) * ((2:ℝ)^k * P) ≤ 2*t * ((2:ℝ)^ℓ * R)
  have he : t * R = (1-t)*P := fkBondWeight_open_product J a e ha
  have ht : 0 ≤ t*R := mul_nonneg (Real.exp_pos _).le (fkBondWeight_nonneg J hJ _)
  calc
    _ = (2:ℝ)^k * (t*R) := by rw [he]; ring
    _ ≤ (2:ℝ)^(ℓ+1) * (t*R) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (fkClusterCount_open_ge a e)) ht
    _ = _ := by rw [pow_succ]; ring


/-- An unconditional opening lower bound for every individual edge,
using the exact open/closed coordinate involution and the weighted count. -/
theorem fkFreeAverage_edge_open_ge (src dst : E → V) (J : E → ℝ) (hJ : ∀ j, 0 ≤ J j)
    (e : E) : (1 - Real.exp (-2 * J e)) / (1 + Real.exp (-2 * J e)) ≤
      fkFreeAverage src dst J (fun a => if a e then 1 else 0) := by
  let μ := fkFreeBondMarginal src dst J
  let Z := fkFreePartition src dst J
  let t := Real.exp (-2 * J e)
  let f (a : E → Bool) := if a e then 0 else μ a
  let g (a : E → Bool) := if a e then μ a else 0
  let flip (a : E → Bool) : E → Bool := Function.update a e (! a e)
  have hflip : Function.Involutive flip := by
    intro a
    funext j
    by_cases h : j = e
    · subst j
      simp [flip]
    · simp [flip, Function.update_of_ne h]
  let φ : (E → Bool) ≃ (E → Bool) := ⟨flip, flip, hflip, hflip⟩
  have hc (a : E → Bool) : (1-t)*f a ≤ 2*t*g (φ a) := by
    change (1-t)*f a ≤ 2*t*g (flip a)
    cases h : a e
    · simpa [f, g, μ, t, flip, h] using fkFreeBondMarginal_open_ge src dst J hJ a e h
    · simp [f, g, flip, h]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (E → Bool))) (fun a _ => hc a)
  have he : (∑ a, g (φ a)) = ∑ a, g a := φ.sum_comp g
  rw [← Finset.mul_sum, ← Finset.mul_sum, he] at h
  have hZ' : Z = (∑ a, g a) + ∑ a, f a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    cases h : a e <;> simp [g, f, h, μ]
  have hZ : 0 < Z := fkFreePartition_pos src dst J hJ
  have ht : 0 < 1+t := by dsimp [t]; positivity
  change (1-t)/(1+t) ≤ (∑ a, μ a * (if a e then 1 else 0))/Z
  have hs : (∑ a, μ a * (if a e then (1:ℝ) else 0)) = ∑ a, g a := by
    apply Finset.sum_congr rfl
    intro a _
    cases h : a e <;> simp [h, g]
  rw [hs, div_le_div_iff₀ ht hZ, hZ']
  nlinarith


/-- Probability that every edge of a finite prescribed family is open.
The uniform single-edge lower bounds multiply because the measure is
the actual positively-associated FK law. -/
theorem fkFreeAverage_all_open_ge (src dst : E → V) (J : E → ℝ)
    (hJ : ∀ j, 0 ≤ J j) (S : Finset E) :
    (∏ e ∈ S, (1 - Real.exp (-2 * J e)) / (1 + Real.exp (-2 * J e))) ≤
      fkFreeAverage src dst J (fun a => if ∀ e ∈ S, a e = true then 1 else 0) := by
  classical
  let p (e : E) := (1 - Real.exp (-2 * J e)) / (1 + Real.exp (-2 * J e))
  let f (T : Finset E) (a : E → Bool) : ℝ := if ∀ e ∈ T, a e = true then 1 else 0
  have hp (e : E) : 0 ≤ p e := by
    dsimp [p]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hJ e]))) (by positivity)
  have hf (T : Finset E) (a : E → Bool) : 0 ≤ f T a := by dsimp [f]; split <;> norm_num
  have hfM (T : Finset E) : Monotone (f T) := by
    intro a b hab
    by_cases h : ∀ e ∈ T, a e = true
    · have hb (e : E) (he : e ∈ T) : b e = true := by
        have hb' := hab e
        rw [h e he] at hb'
        cases hb₀ : b e
        · rw [hb₀] at hb'
          exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) hb')
        · rfl
      unfold f
      rw [ite_eq_left h, ite_eq_left hb]
    · simpa [f, h] using hf T b
  have hassoc (S T : Finset E) :
      fkFreeAverage src dst J (f S) * fkFreeAverage src dst J (f T) ≤
        fkFreeAverage src dst J (fun a => f S a * f T a) := by
    have h := fkFreeBondMarginal_fkg src dst J hJ (f S) (f T) (hf S) (hf T) (hfM S) (hfM T)
    let Z := fkFreePartition src dst J
    have hZ : 0 < Z := fkFreePartition_pos src dst J hJ
    unfold fkFreeAverage
    change (_ / Z) * (_ / Z) ≤ _ / Z
    rw [← mul_div_mul_comm, div_le_iff₀ (mul_pos hZ hZ)]
    have he (A : ℝ) : A / Z * (Z * Z) = Z * A := by field_simp
    rw [he]
    exact h
  change (∏ e ∈ S, p e) ≤ fkFreeAverage src dst J (f S)
  induction S using Finset.induction_on with
  | empty =>
    have h : f ∅ = fun _ => 1 := by ext a; simp [f]
    rw [h, Finset.prod_empty, fkFreeAverage]
    simp only [mul_one]
    change (1:ℝ) ≤ fkFreePartition src dst J / fkFreePartition src dst J
    rw [div_self (fkFreePartition_pos src dst J hJ).ne']
  | insert e S he ih =>
    have he' : p e ≤ fkFreeAverage src dst J (f {e}) := by
      simpa [p, f] using fkFreeAverage_edge_open_ge src dst J hJ e
    have hprod : 0 ≤ ∏ e ∈ S, p e := Finset.prod_nonneg fun j _ => hp j
    rw [Finset.prod_insert he]
    refine (mul_le_mul he' ih hprod ((hp _).trans he')).trans
      ((hassoc {e} S).trans_eq ?_)
    congr 1
    funext a
    by_cases h : a e = true <;> by_cases hS : ∀ j ∈ S, a j = true <;> simp [f, h, hS]


/-- Canonical real indicator, avoiding any dependence on the choice of
decidability instance at a use site. -/
def fkAllOpenIndicator {E : Type*} (S : Finset E) (a : E → Bool) : ℝ :=
  if ∀ e ∈ S, a e = true then 1 else 0

theorem fkFreeAverage_all_open_ge_indicator (src dst : E → V) (J : E → ℝ)
    (hJ : ∀ j, 0 ≤ J j) (S : Finset E) :
    (∏ e ∈ S, (1 - Real.exp (-2 * J e)) / (1 + Real.exp (-2 * J e))) ≤
      fkFreeAverage src dst J (fkAllOpenIndicator S) := by
  have h : fkAllOpenIndicator S = (fun a : E → Bool =>
      if ∀ e ∈ S, a e = true then 1 else 0) := by
    funext a
    by_cases ha : ∀ e ∈ S, a e = true <;> simp [fkAllOpenIndicator, ha]
  rw [h]
  exact fkFreeAverage_all_open_ge src dst J hJ S

end TFIMCKG
