module

public import TFIMCKG.OrderedEdwardsSokal
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Positive association of the exact finite Edwards–Sokal bond marginal.
The cluster count supermodularity is proved by a dimension identity for
spaces of functions constant on connected components. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped BigOperators Classical
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Real functions constant across all open edges. -/
def fkConstantSpace (src dst : E → V) (ω : E → Bool) : Submodule ℝ (V → ℝ) where
  carrier := {s | ∀ e, ω e = true → s (src e) = s (dst e)}
  add_mem' := by
    intro s t hs ht e he
    change s (src e) + t (src e) = s (dst e) + t (dst e)
    rw [hs e he, ht e he]
  zero_mem' _ _ := rfl
  smul_mem' c s hs e he := by change c * s (src e) = c * s (dst e); rw [hs e he]

omit [Fintype V] [Fintype E] in
theorem fkConstant_eq_of_connected {src dst : E → V} {ω : E → Bool}
    (s : fkConstantSpace src dst ω) {x y : V} (hxy : fkIntrinsicConnected src dst ω x y) :
    s.val x = s.val y := by
  induction hxy with
  | rel a b hab =>
    obtain ⟨e, he, rfl, rfl⟩ := hab
    exact s.property e he
  | refl => rfl
  | symm _ _ _ hi => exact hi.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- The actual FK clusters parametrize all edge-constant real functions. -/
def fkConstantSpaceEquiv (src dst : E → V) (ω : E → Bool) :
    fkConstantSpace src dst ω ≃ₗ[ℝ] (Quotient (fkClusterSetoid src dst ω) → ℝ) where
  toFun s := Quotient.lift s.val (fun _ _ hxy => fkConstant_eq_of_connected s hxy)
  invFun c := ⟨fun x => c (Quotient.mk _ x), fun e he =>
    congrArg c (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩))⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := funext fun q => Quotient.inductionOn q (fun _ => rfl)
  map_add' _ _ := funext fun q => Quotient.inductionOn q (fun _ => rfl)
  map_smul' _ _ := funext fun q => Quotient.inductionOn q (fun _ => rfl)

omit [Fintype E] in
theorem fkConstantSpace_finrank (src dst : E → V) (ω : E → Bool) :
    Module.finrank ℝ (fkConstantSpace src dst ω) =
      Fintype.card (Quotient (fkClusterSetoid src dst ω)) := by
  classical
  rw [(fkConstantSpaceEquiv src dst ω).finrank_eq, Module.finrank_fintype_fun_eq_card]

omit [Fintype V] [Fintype E] in
private theorem fkConstantSpace_union (src dst : E → V) (ω η : E → Bool) :
    fkConstantSpace src dst (ω ⊔ η) = fkConstantSpace src dst ω ⊓ fkConstantSpace src dst η := by
  ext s
  change (∀ e, (ω e ⊔ η e) = true → s (src e) = s (dst e)) ↔
    (∀ e, ω e = true → s (src e) = s (dst e)) ∧
    (∀ e, η e = true → s (src e) = s (dst e))
  constructor
  · intro h
    exact ⟨fun e he => h e (by simp [he]), fun e he => h e (by simp [he])⟩
  · intro ⟨h₁,h₂⟩ e he
    cases hω : ω e <;> cases hη : η e <;> simp_all

omit [Fintype E] in
/-- Supermodularity of the cluster count, including isolated vertices and
multiedges. -/
theorem fkClusterCount_supermodular (src dst : E → V) (ω η : E → Bool) :
    Fintype.card (Quotient (fkClusterSetoid src dst ω)) +
      Fintype.card (Quotient (fkClusterSetoid src dst η)) ≤
    Fintype.card (Quotient (fkClusterSetoid src dst (ω ⊓ η))) +
      Fintype.card (Quotient (fkClusterSetoid src dst (ω ⊔ η))) := by
  classical
  simp_rw [← fkConstantSpace_finrank]
  let S := fkConstantSpace src dst ω
  let T := fkConstantSpace src dst η
  have hSup : S ⊔ T ≤ fkConstantSpace src dst (ω ⊓ η) := by
    apply sup_le
    · intro s hs e he
      apply hs e
      cases h : ω e <;> simp_all
    · intro s hs e he
      apply hs e
      cases h : η e <;> simp_all
  have hd := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [fkConstantSpace_union]
  change Module.finrank ℝ S + Module.finrank ℝ T ≤ _
  rw [← hd]
  exact Nat.add_le_add_right (Submodule.finrank_mono hSup) _

private theorem fkBondWeight_mul_modular (J : E → ℝ) (ω η : E → Bool) :
    fkBondWeight J ω * fkBondWeight J η =
      fkBondWeight J (ω ⊓ η) * fkBondWeight J (ω ⊔ η) := by
  unfold fkBondWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  change (if ω e then _ else _) * (if η e then _ else _) =
    (if ω e ⊓ η e then _ else _) * (if ω e ⊔ η e then _ else _)
  cases ω e <;> cases η e <;> simp [mul_comm]

/-- The literal unnormalized free bond marginal. -/
def fkFreeBondMarginal (src dst : E → V) (J : E → ℝ) (ω : E → Bool) : ℝ :=
  ∑ s : V → Bool, fkJointWeight src dst J ω s

/-- Log-supermodularity of the literal Edwards–Sokal free bond marginal. -/
theorem fkFreeBondMarginal_logsupermodular (src dst : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (ω η : E → Bool) :
    fkFreeBondMarginal src dst J ω * fkFreeBondMarginal src dst J η ≤
    fkFreeBondMarginal src dst J (ω ⊓ η) * fkFreeBondMarginal src dst J (ω ⊔ η) := by
  let k (a : E → Bool) := Fintype.card (Quotient (fkClusterSetoid src dst a))
  let P (a : E → Bool) := fkBondWeight J a
  unfold fkFreeBondMarginal
  simp_rw [fkFreeBondWeight_eq_two_pow_clusters]
  change (2:ℝ)^k ω * P ω * ((2:ℝ)^k η * P η) ≤
    (2:ℝ)^k (ω ⊓ η) * P (ω ⊓ η) * ((2:ℝ)^k (ω ⊔ η) * P (ω ⊔ η))
  calc
    _ = (2:ℝ)^(k ω + k η) * (P ω * P η) := by rw [pow_add]; ring
    _ ≤ (2:ℝ)^(k (ω ⊓ η) + k (ω ⊔ η)) * (P ω * P η) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (fkClusterCount_supermodular src dst ω η))
        (mul_nonneg (fkBondWeight_nonneg J hJ ω) (fkBondWeight_nonneg J hJ η))
    _ = _ := by
      rw [show P ω * P η = P (ω ⊓ η) * P (ω ⊔ η) from fkBondWeight_mul_modular J ω η, pow_add]
      ring

/-- FKG positive association for the literal finite free TFIM mesh or any
finite ferromagnetic multigraph with free boundary. -/
theorem fkFreeBondMarginal_fkg (src dst : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f g : (E → Bool) → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (hfmono : Monotone f) (hgmono : Monotone g) :
    (∑ a, fkFreeBondMarginal src dst J a * f a) *
      (∑ a, fkFreeBondMarginal src dst J a * g a) ≤
    (∑ a, fkFreeBondMarginal src dst J a) *
      (∑ a, fkFreeBondMarginal src dst J a * (f a * g a)) := by
  apply fkg f g (fkFreeBondMarginal src dst J) ?_ hf hg hfmono hgmono
    (fkFreeBondMarginal_logsupermodular src dst J hJ)
  intro a
  unfold fkFreeBondMarginal
  rw [fkFreeBondWeight_eq_two_pow_clusters]
  exact mul_nonneg (by positivity) (fkBondWeight_nonneg J hJ a)


/-- True normalization of the free finite FK measure. -/
def fkFreePartition (src dst : E → V) (J : E → ℝ) : ℝ :=
  ∑ ω : E → Bool, fkFreeBondMarginal src dst J ω

theorem fkFreeBondMarginal_nonneg (src dst : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (ω : E → Bool) : 0 ≤ fkFreeBondMarginal src dst J ω := by
  unfold fkFreeBondMarginal
  rw [fkFreeBondWeight_eq_two_pow_clusters]
  exact mul_nonneg (by positivity) (fkBondWeight_nonneg J hJ ω)

theorem fkFreePartition_pos (src dst : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) : 0 < fkFreePartition src dst J := by
  let ω : E → Bool := fun _ => false
  have hω : 0 < fkFreeBondMarginal src dst J ω := by
    unfold fkFreeBondMarginal
    rw [fkFreeBondWeight_eq_two_pow_clusters]
    refine mul_pos (by positivity) ?_
    unfold fkBondWeight
    exact Finset.prod_pos (fun e _ => Real.exp_pos _)
  exact hω.trans_le (Finset.single_le_sum
    (fun a _ => fkFreeBondMarginal_nonneg src dst J hJ a) (Finset.mem_univ ω))

/-- Expectation of a real observable under the exact free FK measure. -/
def fkFreeAverage (src dst : E → V) (J : E → ℝ) (f : (E → Bool) → ℝ) : ℝ :=
  (∑ ω, fkFreeBondMarginal src dst J ω * f ω) / fkFreePartition src dst J

omit [Fintype V] [Fintype E] in
/-- Monotonicity of actual physical connectivity in the open-edge mask. -/
theorem fkIntrinsicConnected_mono {src dst : E → V} {ω η : E → Bool}
    (h : ω ≤ η) {u v : V} (hc : fkIntrinsicConnected src dst ω u v) :
    fkIntrinsicConnected src dst η u v := by
  induction hc with
  | rel x y he =>
    obtain ⟨e, he, hx, hy⟩ := he
    have hh := h e
    rw [he] at hh
    have hη : η e = true := by
      cases hp : η e
      · rw [hp] at hh
        exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) hh)
      · rfl
    exact Relation.EqvGen.rel _ _ ⟨e, hη, hx, hy⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ hi => exact Relation.EqvGen.symm _ _ hi
  | trans _ _ _ _ _ hi hj => exact Relation.EqvGen.trans _ _ _ hi hj

/-- Finite critical-signal transfer step: a connection at two
space–time points and an increasing event connecting the time points on
the same column multiply under FKG. The temporal event may be exactly
no deaths on that column. -/
theorem fkFreeAverage_connection_glue (src dst : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (u v w : V) (P : (E → Bool) → Prop)
    (hP : ∀ ⦃a b⦄, a ≤ b → P a → P b)
    (hconn : ∀ a, P a → fkIntrinsicConnected src dst a v w) :
    fkFreeAverage src dst J (fun a => if fkIntrinsicConnected src dst a u v then 1 else 0) *
    fkFreeAverage src dst J (fun a => if P a then 1 else 0) ≤
      fkFreeAverage src dst J (fun a => if fkIntrinsicConnected src dst a u w then 1 else 0) := by
  classical
  let f (a : E → Bool) : ℝ := if fkIntrinsicConnected src dst a u v then 1 else 0
  let g (a : E → Bool) : ℝ := if P a then 1 else 0
  let j (a : E → Bool) : ℝ := if fkIntrinsicConnected src dst a u w then 1 else 0
  have hf (a : E → Bool) : 0 ≤ f a := by unfold f; split <;> norm_num
  have hg (a : E → Bool) : 0 ≤ g a := by unfold g; split <;> norm_num
  have hfM : Monotone f := by
    intro a b hab
    by_cases hc : fkIntrinsicConnected src dst a u v
    · simp [f, hc, fkIntrinsicConnected_mono hab hc]
    · simpa [f, hc] using hf b
  have hgM : Monotone g := by
    intro a b hab
    by_cases hc : P a
    · simp [g, hc, hP hab hc]
    · simpa [g, hc] using hg b
  have hj (a : E → Bool) : f a * g a ≤ j a := by
    by_cases hf' : fkIntrinsicConnected src dst a u v <;> by_cases hg' : P a
    · have hh : fkIntrinsicConnected src dst a u w := Relation.EqvGen.trans _ _ _ hf' (hconn a hg')
      simp [f, g, j, hf', hg', hh]
    all_goals simp [f, g, j, hf', hg']; split <;> norm_num
  have hfg := fkFreeBondMarginal_fkg src dst J hJ f g hf hg hfM hgM
  let Z := fkFreePartition src dst J
  have hZ : 0 < Z := fkFreePartition_pos src dst J hJ
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (E → Bool)))
    (fun a _ => mul_le_mul_of_nonneg_left (hj a) (fkFreeBondMarginal_nonneg src dst J hJ a))
  change fkFreeAverage src dst J f * fkFreeAverage src dst J g ≤ fkFreeAverage src dst J j
  unfold fkFreeAverage
  change (_ / Z) * (_ / Z) ≤ _ / Z
  rw [← mul_div_mul_comm, div_le_iff₀ (mul_pos hZ hZ)]
  rw [show (∑ a, fkFreeBondMarginal src dst J a * j a) / Z * (Z * Z) =
    Z * ∑ a, fkFreeBondMarginal src dst J a * j a by field_simp]
  exact hfg.trans (mul_le_mul_of_nonneg_left hsum hZ.le)

end TFIMCKG
