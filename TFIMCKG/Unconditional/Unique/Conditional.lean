module

public import TFIMCKG.FiniteFKCorrelation
public import TFIMCKG.OrderedFKMeshMoments

/-!
# Reading spin products from disjoint blocks of FK edges

Conditioned on the colors, every link is an independent Bernoulli bit.
We use products of affine functions of the events that a block has no
marks. The prescribed value is true on time links and false on bridges.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Unique
open scoped Classical

section Bits
variable {E V I Ω : Type} [Fintype E]

def openProb (s d : E → V) (J : E → ℝ) (σ : V → Bool) (e : E) : ℝ :=
  if σ (s e) = σ (d e) then 1 - Real.exp (-2 * J e) else 0

private theorem joint_factor (s d : E → V) (J : E → ℝ) (σ : V → Bool) (ω : E → Bool) :
    fkJointWeight s d J ω σ =
      (∑ a, fkJointWeight s d J a σ) * bernoulliProductMass (openProb s d J σ) ω := by
  let c (e : E) := if σ (s e) = σ (d e) then 1 else Real.exp (-2 * J e)
  have hf (a : E → Bool) : fkJointWeight s d J a σ =
      (∏ e, c e) * bernoulliProductMass (openProb s d J σ) a := by
    unfold bernoulliProductMass
    rw [← Finset.prod_mul_distrib]
    by_cases h : fkColorCompatible s d a σ
    · rw [fkJointWeight, ite_eq_left h, fkBondWeight]
      apply Finset.prod_congr rfl
      intro e _
      cases ha : a e with
      | true => simp [h e ha, c, openProb, bernoulliBitMass]
      | false =>
        by_cases he : σ (s e) = σ (d e) <;> simp [he, c, openProb, bernoulliBitMass]
    · rw [fkJointWeight, ite_eq_right h]
      unfold fkColorCompatible at h
      push Not at h
      obtain ⟨e, he, hne⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e)
        (by simp [he, hne, openProb, bernoulliBitMass])
  simp_rw [hf, ← Finset.mul_sum, bernoulliProduct_totalMass, mul_one]

/-- Indicator of the prescribed values on a block. -/
def clear (b ω : E → Bool) (B : Finset E) : ℝ :=
  ∏ e ∈ B, if ω e = b e then (1 : ℝ) else 0

theorem clear_eq (b ω : E → Bool) (B : Finset E) :
    clear b ω B = if ∀ e ∈ B, ω e = b e then 1 else 0 := by
  split
  · rename_i h
    exact Finset.prod_eq_one (fun e he => ite_eq_left (h e he))
  · rename_i h
    push Not at h
    obtain ⟨e, he, hn⟩ := h
    exact Finset.prod_eq_zero he (ite_eq_right hn)

private theorem bit_moment (p : E → ℝ) (b : E → Bool) (B : Finset E) :
    ∑ ω, bernoulliProductMass p ω * clear b ω B =
      ∏ e ∈ B, bernoulliBitMass (p e) (b e) := by
  let f (e : E) (t : Bool) :=
    bernoulliBitMass (p e) t * (if e ∈ B then (if t = b e then 1 else 0) else 1)
  have hw (ω : E → Bool) :
      bernoulliProductMass p ω * clear b ω B = ∏ e, f e (ω e) := by
    unfold f bernoulliProductMass clear
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
    simp
  have he (e : E) : ∑ t, f e t = if e ∈ B then bernoulliBitMass (p e) (b e) else 1 := by
    by_cases h : e ∈ B
    · simp [f, h]
    · simp [f, h, bernoulliBitMass]
  simp_rw [hw]
  rw [show (∑ ω : E → Bool, ∏ e, f e (ω e)) = ∏ e, ∑ t, f e t from
    by simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset (Finset.univ : Finset Bool) f]
  simp_rw [he]
  rw [← Finset.prod_filter]
  simp

private theorem affine [Fintype Ω] (w : Ω → ℝ) (X : I → Ω → ℝ) (p : I → ℝ)
    (S : Finset I) (H : ∀ T ⊆ S, (∑ ω, w ω * ∏ i ∈ T, X i ω) = ∏ i ∈ T, p i)
    (a b : I → ℝ) :
    (∑ ω, w ω * ∏ i ∈ S, (a i * X i ω + b i)) = ∏ i ∈ S, (a i * p i + b i) := by
  simp_rw [Finset.prod_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  simp_rw [Finset.prod_mul_distrib]
  rw [← H T (Finset.mem_powerset.mp hT), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem joint_blocks (s d : E → V) (J : E → ℝ) (σ : V → Bool)
    (S : Finset I) (B : I → Finset E) (hB : Set.PairwiseDisjoint (↑S) B)
    (z : E → Bool) (a b : I → ℝ) :
    (∑ ω, fkJointWeight s d J ω σ * ∏ i ∈ S, (a i * clear z ω (B i) + b i)) =
      (∑ ω, fkJointWeight s d J ω σ) *
        ∏ i ∈ S, (a i * (∏ e ∈ B i, bernoulliBitMass (openProb s d J σ e) (z e)) + b i) := by
  let p := openProb s d J σ
  have h (T : Finset I) (hT : T ⊆ S) :
      (∑ ω, bernoulliProductMass p ω * ∏ i ∈ T, clear z ω (B i)) =
        ∏ i ∈ T, ∏ e ∈ B i, bernoulliBitMass (p e) (z e) := by
    have hd : Set.PairwiseDisjoint (↑T) B := fun _ hi _ hj hne => hB (hT hi) (hT hj) hne
    unfold clear
    simp_rw [← Finset.prod_biUnion hd]
    exact bit_moment p z (T.biUnion B)
  calc
    _ = (∑ ω, fkJointWeight s d J ω σ) * ∑ ω, bernoulliProductMass p ω *
        ∏ i ∈ S, (a i * clear z ω (B i) + b i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      rw [joint_factor s d J σ ω, mul_assoc]
    _ = _ := congrArg ((∑ ω, fkJointWeight s d J ω σ) * ·)
      (affine (bernoulliProductMass p) (fun i ω => clear z ω (B i))
        (fun i => ∏ e ∈ B i, bernoulliBitMass (p e) (z e)) S h a b)

end Bits

/-- Conditional means of the estimator have norm at most one. On the
good masks every compatible spin configuration gives the desired pair.
Consequently the error uses only the marginal probability of bad masks. -/
theorem connection_approx {E V : Type} [Fintype E] [Fintype V]
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (u v : V)
    (F : (E → Bool) → ℝ) (G : (V → Bool) → ℝ) (bad : (E → Bool) → Prop)
    (hF : ∀ σ, (∑ ω, fkJointWeight s d J ω σ * F ω) =
      (∑ ω, fkJointWeight s d J ω σ) * G σ)
    (hG : ∀ σ, |G σ| ≤ 1)
    (hGood : ∀ ω σ, fkColorCompatible s d ω σ → ¬ bad ω →
      G σ = spin (σ u) * spin (σ v)) :
    |fkFreeAverage s d J (fun ω => if fkIntrinsicConnected s d ω u v then 1 else 0) -
      fkFreeAverage s d J F| ≤ 2 * fkFreeAverage s d J (fun ω => if bad ω then 1 else 0) := by
  let W := fkJointWeight s d J
  have test : fkFreeAverage s d J F =
      (∑ σ, ∑ ω, G σ * W ω σ) / fkFreePartition s d J := by
    unfold fkFreeAverage fkFreeBondMarginal
    apply congrArg (· / fkFreePartition s d J)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [hF, ← Finset.mul_sum, mul_comm]
  have conn : fkFreeAverage s d J (fun ω => if fkIntrinsicConnected s d ω u v then 1 else 0) =
      (∑ σ, ∑ ω, spin (σ u) * spin (σ v) * W ω σ) / fkFreePartition s d J := by
    rw [← fkFreeSpin_twoPoint_eq_connection, fkSpinExpectation_eq_joint]
    exact congrArg (_ / ·) (Finset.sum_comm)
  have bound (σ : V → Bool) (ω : E → Bool) :
      |spin (σ u) * spin (σ v) * W ω σ - G σ * W ω σ| ≤
       2 * (W ω σ * if bad ω then 1 else 0) := by
    by_cases h : fkColorCompatible s d ω σ
    · have hw : 0 ≤ W ω σ := by
        rw [show W ω σ = fkBondWeight J ω from ite_eq_left h]
        exact fkBondWeight_nonneg J hJ ω
      by_cases hb : bad ω
      · rw [ite_eq_left hb, mul_one, ← sub_mul, abs_mul, abs_of_nonneg hw]
        apply mul_le_mul_of_nonneg_right _ hw
        refine (abs_sub _ _).trans ?_
        have he : |spin (σ u) * spin (σ v)| = 1 := by
          cases σ u <;> cases σ v <;> norm_num [spin]
        linarith only [he, hG σ]
      · simp [hb, hGood ω σ h hb]
    · simp [W, fkJointWeight, h]
  rw [test, conn, ← sub_div, abs_div, abs_of_pos (fkFreePartition_pos s d J hJ)]
  unfold fkFreeAverage
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (fkFreePartition_pos s d J hJ).le
  unfold fkFreeBondMarginal
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun ω σ => 2 * (fkJointWeight s d J ω σ *
    (if bad ω then 1 else 0))), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => bound σ ω)

end TFIMCKG.Unique
