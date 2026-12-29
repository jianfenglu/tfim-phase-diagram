module
public import TFIMCKG.Unconditional.DSS.Tilt

/-! # The two inductions for Ding–Song–Sun

Reverse the second spin system. The symmetric increment then becomes the
common nonnegative field `h`, and the arbitrary backgrounds are `g` and `-g`.
The lower bound propagated alongside the DSS bound gives the ordering of
the two conditional means needed in the next size. -/

@[expose] public noncomputable section
namespace TFIMCKG.FiniteDSS

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Monotonicity and the DSS comparison with a fixed common field. -/
def Centered (A : V → V → ℝ) (h : V → ℝ) : Prop :=
  ∀ (g : V → ℝ) (x : V),
    0 ≤ mag A (h + g) x + mag A (h - g) x ∧
    mag A (h + g) x + mag A (h - g) x ≤ 2 * mag A h x

private theorem centered_zero (A : V → V → ℝ) : Centered A 0 := by
  intro g x
  have h := mag_neg A 0 x
  rw [neg_zero] at h
  rw [zero_add, zero_sub, mag_neg]
  constructor <;> linarith only [h]

private theorem mixture_sum_le {p q a b c e m n d : ℝ} (hd : 1 ≤ d)
    (hp : p ≤ 1/d * a + (1 - 1/d) * c)
    (hq : q ≤ 1/d * b + (1 - 1/d) * e)
    (hab : a + b ≤ 2*m) (hce : c + e ≤ 2*n) :
    p + q ≤ 2 * (n - (n - m) / d) := by
  have hp' : 0 ≤ 1/d := div_nonneg zero_le_one (zero_le_one.trans hd)
  have hq' := sub_nonneg.mpr (div_le_self zero_le_one hd)
  calc
    _ ≤ _ := add_le_add hp hq
    _ = 1/d * (a+b) + (1 - 1/d) * (c+e) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hab hp')
      (mul_le_mul_of_nonneg_left hce hq')
    _ = _ := by ring

/-- Insert one common field increment. The hypothesis at `h` is used twice,
first at the tilted vertex and then at the observed one. -/
private theorem centered_toggle (A : V → V → ℝ) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (h : V → ℝ) (v : V) {t : ℝ} (ht : 0 ≤ t)
    (ih : Centered A h)
    (hmono : ∀ f x, pin A f x v false ≤ pin A f x v true)
    (hpin : ∀ g x, pin A (h+g) x v true + pin A (h-g) x v true ≤ 2 * pin A h x v true) :
    Centered A (disorderedDSSFieldToggle h v t) := by
  intro g x
  have e₁ : disorderedDSSFieldToggle h v t + g = disorderedDSSFieldToggle (h+g) v t := by
    funext i
    simp only [disorderedDSSFieldToggle, Pi.add_apply]
    ring
  have e₂ : disorderedDSSFieldToggle h v t - g = disorderedDSSFieldToggle (h-g) v t := by
    funext i
    simp only [disorderedDSSFieldToggle, Pi.sub_apply]
    ring
  rw [e₁, e₂]
  constructor
  · exact (ih g x).1.trans <| add_le_add
      (mag_le_mag_toggle A hs hd _ x v ht (hmono _ x))
      (mag_le_mag_toggle A hs hd _ x v ht (hmono _ x))
  have hv := (ih g v).2
  simp only [mag_eq_plusProb A hs hd] at hv
  have hsum : plusProb A (h+g) v + plusProb A (h-g) v ≤ 2 * plusProb A h v := by
    linarith only [hv]
  obtain ⟨u, hu, hu'⟩ := exists_shift
    (plusProb_pos A (h+g) v) (plusProb_pos A (h-g) v)
    (plusProb_pos A h v) (plusProb_le_one A h v) hsum ht
  have e₃ : h + disorderedDSSFieldToggle g v u = disorderedDSSFieldToggle (h+g) v u := by
    funext i
    simp only [disorderedDSSFieldToggle, Pi.add_apply]
    ring
  have e₄ : h - disorderedDSSFieldToggle g v u = disorderedDSSFieldToggle (h-g) v (-u) := by
    funext i
    by_cases hi : i = v <;> simp [disorderedDSSFieldToggle, hi]
    ring
  have hbg := (ih (disorderedDSSFieldToggle g v u) x).2
  rw [e₃, e₄] at hbg
  rw [mag_toggle A hs hd h x v t]
  exact mixture_sum_le (one_le_tiltDen (plusProb_pos A h v).le ht)
    (mag_toggle_le A hs hd _ x v (hmono _ x) hu)
    (mag_toggle_le A hs hd _ x v (hmono _ x) hu') hbg (hpin g x)

/-- The lower bound on the smaller system orders the two conditional means.
The common field there consists of the interactions with the removed spin. -/
private theorem pin_order (A : V → V → ℝ) (hn : ∀ i j, 0 ≤ A i j) (v : V)
    (ih : ∀ k, (∀ i, 0 ≤ k i) → Centered (cut A v) k) (f : V → ℝ) (x : V) :
    pin A f x v false ≤ pin A f x v true := by
  by_cases hx : x = v
  · simp [pin, hx, spin]
  let k : {i // i ≠ v} → ℝ := fun i => A v i
  let r : {i // i ≠ v} → ℝ := fun i => f i
  have he : cutField A f v true = k + r := by
    funext i
    simp [cutField, k, r, spin, add_comm]
  have he' : cutField A f v false = -(k - r) := by
    funext i
    simp [cutField, k, r, spin, sub_eq_add_neg]
  simp only [pin, dite_eq_right hx, he, he', mag_neg]
  linarith only [(ih k (fun i => hn v i) r ⟨x,hx⟩).1]

/-- For a plus pin, deletion adds nonnegative couplings to the common field. -/
private theorem pin_sum_le (A : V → V → ℝ) (hn : ∀ i j, 0 ≤ A i j) (v : V)
    (ih : ∀ k, (∀ i, 0 ≤ k i) → Centered (cut A v) k)
    (h : V → ℝ) (hh : ∀ i, 0 ≤ h i) (g : V → ℝ) (x : V) :
    pin A (h+g) x v true + pin A (h-g) x v true ≤ 2 * pin A h x v true := by
  by_cases hx : x = v
  · norm_num [pin, hx, spin]
  let k := cutField A h v true
  let r : {i // i ≠ v} → ℝ := fun i => g i
  have hk (i) : 0 ≤ k i := by
    simpa [k, cutField, spin] using add_nonneg (hh i) (hn v i)
  have he : cutField A (h+g) v true = k + r := by
    funext i
    simp only [cutField, k, r, Pi.add_apply]
    ring
  have he' : cutField A (h-g) v true = k - r := by
    funext i
    simp only [cutField, k, r, Pi.sub_apply]
    ring
  simp only [pin, dite_eq_right hx, he, he']
  exact (ih k hk r ⟨x,hx⟩).2

private theorem centered_of_cut (A : V → V → ℝ) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (hn : ∀ i j, 0 ≤ A i j)
    (ih : ∀ v k, (∀ i, 0 ≤ k i) → Centered (cut A v) k) :
    ∀ h, (∀ i, 0 ≤ h i) → Centered A h := by
  have aux (s : Finset V) :
      ∀ h, (∀ i, 0 ≤ h i) → (∀ i, i ∉ s → h i = 0) → Centered A h := by
    induction s using Finset.induction_on with
    | empty =>
      intro h _ hzero
      have he : h = 0 := funext (fun i => hzero i (by simp))
      rw [he]
      exact centered_zero A
    | @insert v s _ ihs =>
      intro h hh hzero
      let k := Function.update h v 0
      have hk (i) : 0 ≤ k i := by
        by_cases hi : i = v
        · simp [k, hi]
        · simp [k, hi, hh i]
      have hk₀ (i) (hi : i ∉ s) : k i = 0 := by
        by_cases hiv : i = v
        · simp [k, hiv]
        · simpa [k, hiv] using hzero i (by simp [hi, hiv])
      have he : h = disorderedDSSFieldToggle k v (h v) := by
        funext i
        by_cases hi : i = v <;> simp [k, disorderedDSSFieldToggle, hi]
      rw [he]
      exact centered_toggle A hs hd k v (hh v) (ihs k hk hk₀)
        (pin_order A hn v (ih v)) (pin_sum_le A hn v (ih v) k hk)
  exact fun h hh => aux Finset.univ h hh (by simp)

/-- Finite real fields and any support of the nonnegative increment. -/
theorem centered {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 0) (hn : ∀ i j, 0 ≤ A i j) :
    ∀ h, (∀ i, 0 ≤ h i) → Centered A h := by
  apply centered_of_cut A hs hd hn
  intro v
  exact centered (cut A v) (fun i j => hs i j) (fun i => hd i) (fun i j => hn i j)
termination_by Fintype.card V
decreasing_by exact Fintype.card_subtype_lt (p := fun i => i ≠ v) (x := v) (by simp)

end TFIMCKG.FiniteDSS
