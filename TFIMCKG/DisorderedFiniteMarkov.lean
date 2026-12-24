module
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
/-! An exact stationary law for any stochastic finite transition kernel,
obtained by compact Cesàro averaging. This is used for the ordered
coupled-spin carrier, without a spectral gap or an ergodicity premise. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped BigOperators Classical Topology

variable {S : Type*} [Fintype S]

def disorderedFiniteLaw (q : S→ℝ) : Prop := (∀ x,0≤q x) ∧ ∑ x,q x=1

def disorderedFiniteStochastic (K : S→S→ℝ) : Prop :=
  ∀ x, disorderedFiniteLaw (K x)

def disorderedFinitePush (K : S→S→ℝ) (p : S→ℝ) : S→ℝ :=
  fun y=>∑ x,p x*K x y

theorem disorderedFinitePush_law {K : S→S→ℝ} {p : S→ℝ}
    (hK : disorderedFiniteStochastic K) (hp : disorderedFiniteLaw p) :
    disorderedFiniteLaw (disorderedFinitePush K p) := by
  constructor
  · intro y
    exact Finset.sum_nonneg (fun x _=>mul_nonneg (hp.1 x) ((hK x).1 y))
  · unfold disorderedFinitePush
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,fun x => (hK x).2,mul_one]
    exact hp.2

theorem disorderedFiniteLaw_le_one {p : S→ℝ} (hp : disorderedFiniteLaw p) (x : S) :
    p x≤1 :=
  (Finset.single_le_sum (fun i _=>hp.1 i) (Finset.mem_univ x)).trans_eq hp.2

def disorderedFiniteOrbit (K : S→S→ℝ) (p : S→ℝ) : ℕ→S→ℝ
  | 0=>p
  | n+1=>disorderedFinitePush K (disorderedFiniteOrbit K p n)

theorem disorderedFiniteOrbit_law {K : S→S→ℝ} {p : S→ℝ}
    (hK : disorderedFiniteStochastic K) (hp : disorderedFiniteLaw p) (n : ℕ) :
    disorderedFiniteLaw (disorderedFiniteOrbit K p n) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact disorderedFinitePush_law hK ih

private def disorderedFiniteAverage (K : S→S→ℝ) (p : S→ℝ) (n : ℕ) : S→ℝ :=
  fun y=>((n:ℝ)+1)⁻¹*∑ t ∈ Finset.range (n+1),disorderedFiniteOrbit K p t y

private theorem disorderedFiniteAverage_law {K : S→S→ℝ} {p : S→ℝ}
    (hK : disorderedFiniteStochastic K) (hp : disorderedFiniteLaw p) (n : ℕ) :
    disorderedFiniteLaw (disorderedFiniteAverage K p n) := by
  constructor
  · intro y
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun t _=>
      (disorderedFiniteOrbit_law hK hp t).1 y))
  · unfold disorderedFiniteAverage
    rw [←Finset.mul_sum,Finset.sum_comm]
    simp_rw [fun t => (disorderedFiniteOrbit_law hK hp t).2]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one]
    exact inv_mul_cancel₀ (by positivity)

private theorem disorderedFiniteAverage_defect (K : S→S→ℝ) (p : S→ℝ) (n : ℕ) (y : S) :
    disorderedFinitePush K (disorderedFiniteAverage K p n) y - disorderedFiniteAverage K p n y =
      ((n:ℝ)+1)⁻¹*(disorderedFiniteOrbit K p (n+1) y-p y) := by
  unfold disorderedFinitePush disorderedFiniteAverage
  simp_rw [mul_assoc,Finset.sum_mul,←Finset.mul_sum]
  rw [Finset.sum_comm]
  change ((n:ℝ)+1)⁻¹*(∑ t ∈ Finset.range (n+1),disorderedFiniteOrbit K p (t+1) y) -
    ((n:ℝ)+1)⁻¹*(∑ t ∈ Finset.range (n+1),disorderedFiniteOrbit K p t y) = _
  have hTot := Finset.sum_range_succ (fun t=>disorderedFiniteOrbit K p t y) (n+1)
  have hShift := Finset.sum_range_succ' (fun t=>disorderedFiniteOrbit K p t y) (n+1)
  change _ = _ + p y at hShift
  rw [←mul_sub]
  congr 1
  linarith only [hTot,hShift]

theorem disorderedFinite_stationary_exists [Nonempty S] (K : S→S→ℝ)
    (hK : disorderedFiniteStochastic K) :
    ∃ p : S→ℝ, disorderedFiniteLaw p ∧ disorderedFinitePush K p=p := by
  obtain ⟨o⟩ := ‹Nonempty S›
  let p₀ (x : S) : ℝ := if x=o then 1 else 0
  have h₀ : disorderedFiniteLaw p₀ := by
    constructor
    · intro x; dsimp [p₀]; split <;> norm_num
    · simp [p₀]
  let f := disorderedFiniteAverage K p₀
  have hf (n : ℕ) : f n∈stdSimplex ℝ S := disorderedFiniteAverage_law hK h₀ n
  obtain ⟨p,hp,φ,hφ,hlim⟩ := (isCompact_stdSimplex ℝ S).tendsto_subseq hf
  have hp' : disorderedFiniteLaw p := hp
  refine ⟨p,hp',?_⟩
  funext y
  have hC : Continuous (fun q : S→ℝ => disorderedFinitePush K q y-q y) := by
    unfold disorderedFinitePush
    fun_prop
  have hD : Tendsto ((fun q=>disorderedFinitePush K q y-q y) ∘ (f ∘ φ)) atTop
      (𝓝 (disorderedFinitePush K p y-p y)) := (hC.continuousAt.tendsto.comp hlim)
  have hsmall : Tendsto (fun n=>disorderedFinitePush K (f n) y-f n y) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
      (by simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)))
    apply Eventually.of_forall
    intro n
    change ‖disorderedFinitePush K (disorderedFiniteAverage K p₀ n) y-
      disorderedFiniteAverage K p₀ n y‖≤_
    rw [disorderedFiniteAverage_defect,norm_mul,Real.norm_of_nonneg (by positivity)]
    have hL := disorderedFiniteOrbit_law hK h₀ (n+1)
    have hh : ‖disorderedFiniteOrbit K p₀ (n+1) y-p₀ y‖≤1 := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [hL.1 y,disorderedFiniteLaw_le_one h₀ y],
        by linarith only [disorderedFiniteLaw_le_one hL y,h₀.1 y]⟩
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (mul_one _)
  exact sub_eq_zero.mp (tendsto_nhds_unique hD (hsmall.comp hφ.tendsto_atTop))

end TFIMCKG
