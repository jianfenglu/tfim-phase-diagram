module
public import TFIMCKG.DisorderedDSSSimpleGraph
public import Mathlib.Logic.Equiv.Bool

/-! # Conditioning a matrix Ising law at one site

Dropping the fixed spin from the double sum adds a field to every remaining
vertex. We retain both conditional means even when the observed spin itself
is the spin conditioned on. -/

@[expose] public noncomputable section
namespace TFIMCKG.FiniteDSS
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Magnetization at the indicated vertex for the whole field `h`. -/
def mag (A : V → V → ℝ) (h : V → ℝ) (x : V) : ℝ :=
  disorderedLawMean (disorderedSpinNormalized (disorderedDSSMatrixWeight A h))
    (fun s => spin (s x))

private theorem mag_eq_div (A : V → V → ℝ) (h : V → ℝ) (x : V) :
    mag A h x = (∑ s, disorderedDSSMatrixWeight A h s * spin (s x)) /
      ∑ s, disorderedDSSMatrixWeight A h s := by
  simp only [mag, disorderedLawMean, disorderedSpinNormalized, div_mul_eq_mul_div,
    Finset.sum_div]

theorem mag_neg (A : V → V → ℝ) (h : V → ℝ) (x : V) :
    mag A (-h) x = -mag A h x := by
  let e := Equiv.arrowCongr (Equiv.refl V) Equiv.boolNot
  have hs (s : SpinConfig V) (y : V) : spin (e s y) = -spin (s y) := spin_not _
  have hw (s : SpinConfig V) :
      disorderedDSSMatrixWeight A (-h) (e s) = disorderedDSSMatrixWeight A h s := by
    simp only [disorderedDSSMatrixWeight, hs, Pi.neg_apply, mul_neg, neg_mul, neg_neg]
  rw [mag_eq_div, mag_eq_div, ← e.sum_comp (disorderedDSSMatrixWeight A (-h)),
    ← e.sum_comp (fun s => disorderedDSSMatrixWeight A (-h) s * spin (s x))]
  simp only [hw, hs, mul_neg, Finset.sum_neg_distrib, neg_div]

/-- Interaction on the remaining vertices. -/
def cut (A : V → V → ℝ) (v : V) (i j : {i // i ≠ v}) : ℝ := A i j

/-- The field remaining after fixing the spin at `v` to `b`. -/
def cutField (A : V → V → ℝ) (h : V → ℝ) (v : V) (b : Bool)
    (i : {i // i ≠ v}) : ℝ := h i + A v i * spin b

/-- The two pieces of the partition sum, indexed by the spin at `v`. -/
def mass (A : V → V → ℝ) (h : V → ℝ) (v : V) (b : Bool) : ℝ :=
  Real.exp (h v * spin b) * ∑ s, disorderedDSSMatrixWeight (cut A v) (cutField A h v b) s

/-- Magnetization conditional on the value of the spin at `v`. -/
def pin (A : V → V → ℝ) (h : V → ℝ) (x v : V) (b : Bool) : ℝ :=
  if hx : x = v then spin b else mag (cut A v) (cutField A h v b) ⟨x, hx⟩

theorem mass_pos (A : V → V → ℝ) (h : V → ℝ) (v : V) (b : Bool) :
    0 < mass A h v b :=
  mul_pos (Real.exp_pos _) <| disorderedSpinNormalized_den_pos _ (fun _ => Real.exp_pos _)

private theorem weight_cut (A : V → V → ℝ) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (h : V → ℝ) (v : V) (s : SpinConfig V) :
    disorderedDSSMatrixWeight A h s = Real.exp (h v * spin (s v)) *
      disorderedDSSMatrixWeight (cut A v) (cutField A h v (s v)) (fun i => s i) := by
  let F (i j : V) := A i j * spin (s i) * spin (s j)
  have row (i : V) : ∑ j, F i j = F i v + ∑ j : {j // j ≠ v}, F i j :=
    Fintype.sum_eq_add_sum_subtype_ne _ v
  have hcross : (∑ i : {i // i ≠ v}, F i v) = (∑ i : {i // i ≠ v}, F v i) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold F
    rw [hs i v]
    ring
  have hE : (∑ i, ∑ j, F i j) = 2 * (∑ i : {i // i ≠ v}, F v i) +
      ∑ i : {i // i ≠ v}, ∑ j : {j // j ≠ v}, F i j := by
    have hv : F v v = 0 := by simp [F, hd]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ v]
    simp_rw [row, Finset.sum_add_distrib]
    rw [hcross, hv]
    ring
  have hF : (∑ i, h i * spin (s i)) =
      h v * spin (s v) + ∑ i : {i // i ≠ v}, h i * spin (s i) :=
    Fintype.sum_eq_add_sum_subtype_ne _ v
  unfold disorderedDSSMatrixWeight
  rw [← Real.exp_add, hF]
  congr 1
  simp only [cut, cutField, add_mul, Finset.sum_add_distrib]
  unfold F at hE
  rw [hE]
  ring

private theorem weight_split (A : V → V → ℝ) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (h : V → ℝ) (v : V) (b : Bool)
    (s : SpinConfig {i // i ≠ v}) :
    disorderedDSSMatrixWeight A h ((Equiv.funSplitAt v Bool).symm (b,s)) =
      Real.exp (h v * spin b) * disorderedDSSMatrixWeight (cut A v) (cutField A h v b) s := by
  have e := (Equiv.funSplitAt v Bool).apply_symm_apply (b,s)
  have h₁ : ((Equiv.funSplitAt v Bool).symm (b,s)) v = b := congrArg Prod.fst e
  have h₂ : (fun i : {i // i ≠ v} => ((Equiv.funSplitAt v Bool).symm (b,s)) i) = s :=
    congrArg Prod.snd e
  rw [weight_cut A hs hd h v, h₁, h₂]

private theorem mass_eq_sum (A : V → V → ℝ) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (h : V → ℝ) (v : V) (b : Bool) :
    (∑ s, disorderedDSSMatrixWeight A h ((Equiv.funSplitAt v Bool).symm (b,s))) =
      mass A h v b := by
  simp only [weight_split A hs hd, mass, Finset.mul_sum]

private theorem sum_mul_spin_eq_mass_mul_pin (A : V → V → ℝ) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (h : V → ℝ) (x v : V) (b : Bool) :
    (∑ s, disorderedDSSMatrixWeight A h ((Equiv.funSplitAt v Bool).symm (b,s)) *
      spin (((Equiv.funSplitAt v Bool).symm (b,s)) x)) =
      mass A h v b * pin A h x v b := by
  unfold pin
  split
  · next hx =>
      subst x
      have hx (s : SpinConfig {i // i ≠ v}) :
          ((Equiv.funSplitAt v Bool).symm (b,s)) v = b :=
        congrArg Prod.fst ((Equiv.funSplitAt v Bool).apply_symm_apply (b,s))
      simp only [hx, ← Finset.sum_mul, mass_eq_sum A hs hd]
  · next hx =>
      have hx' (s : SpinConfig {i // i ≠ v}) :
          ((Equiv.funSplitAt v Bool).symm (b,s)) x = s ⟨x, hx⟩ :=
        congrFun (congrArg Prod.snd ((Equiv.funSplitAt v Bool).apply_symm_apply (b,s))) ⟨x, hx⟩
      have hZ := disorderedSpinNormalized_den_pos
        (disorderedDSSMatrixWeight (cut A v) (cutField A h v b)) (fun _ => Real.exp_pos _)
      simp only [hx', weight_split A hs hd, mag_eq_div, mass, mul_assoc, ← Finset.mul_sum]
      rw [mul_div_cancel₀ _ hZ.ne']

private theorem sum_split (v : V) (F : SpinConfig V → ℝ) :
    ∑ s, F s =
      (∑ s, F ((Equiv.funSplitAt v Bool).symm (true,s))) +
      (∑ s, F ((Equiv.funSplitAt v Bool).symm (false,s))) := by
  rw [← (Equiv.funSplitAt v Bool).symm.sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Decompose the mean using the two values at `v`. -/
theorem mag_split (A : V → V → ℝ) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (h : V → ℝ) (x v : V) :
    mag A h x = (mass A h v true * pin A h x v true + mass A h v false * pin A h x v false) /
      (mass A h v true + mass A h v false) := by
  rw [mag_eq_div, sum_split v (disorderedDSSMatrixWeight A h),
    sum_split v (fun s => disorderedDSSMatrixWeight A h s * spin (s x))]
  simp only [sum_mul_spin_eq_mass_mul_pin A hs hd, mass_eq_sum A hs hd]

end TFIMCKG.FiniteDSS
