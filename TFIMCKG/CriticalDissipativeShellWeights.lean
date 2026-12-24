module
public import TFIMCKG.CriticalDissipativeFiniteMax

/-! The fixed spatial exponential weight pays overlap by a sitewise
row sum. No overlap-chain counting or distinct-shell hypothesis. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Topology BigOperators Interval

variable {V ι J : Type*}

def criticalDissipativeWeight (r : V→ℝ) (μ : ℝ) (X : Finset V) : ℝ :=
  ∑ x∈X,Real.exp (-μ*r x)

theorem criticalDissipativeWeight_pos (r : V→ℝ) (μ : ℝ)
    (X : Finset V) (hX : X.Nonempty) : 0<criticalDissipativeWeight r μ X := by
  obtain ⟨x,hx⟩ := hX
  exact (Real.exp_pos _).trans_le (Finset.single_le_sum (fun _ _=>Real.exp_nonneg _) hx)

theorem criticalDissipativeWeight_shell_le (r : V→ℝ) (μ D : ℝ) (hμ : 0≤μ)
    (Z : Finset V) (x : V) (hD : ∀ y∈Z,r x-r y≤D) :
    criticalDissipativeWeight r μ Z≤(Z.card:ℝ)*Real.exp (μ*D)*Real.exp (-μ*r x) := by
  unfold criticalDissipativeWeight
  calc
    _ ≤∑ _y∈Z,Real.exp (μ*D)*Real.exp (-μ*r x) := by
      apply Finset.sum_le_sum
      intro y hy
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (hD y hy) hμ]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

def criticalDissipativeOverlapCoeff (X Z : Finset V) (q : ℝ) : ℝ :=
  if Disjoint X Z then 0 else q

theorem criticalDissipativeOverlapCoeff_nonneg (X Z : Finset V) (q : ℝ) (hq : 0≤q) :
    0≤criticalDissipativeOverlapCoeff X Z q := by
  by_cases h : Disjoint X Z <;> simp [criticalDissipativeOverlapCoeff,h,hq]

theorem criticalDissipativeOverlap_weighted_row [Fintype J]
    (r : V→ℝ) (μ κ : ℝ) (hμ : 0≤μ)
    (Z : J→Finset V) (q d : J→ℝ) (hq : ∀ j,0≤q j)
    (hD : ∀ j x, x∈Z j → ∀ y∈Z j, r x-r y≤d j)
    (hRows : ∀x,∑ j,(if x∈Z j then q j*((Z j).card:ℝ)*Real.exp (μ*d j) else 0)≤κ)
    (X : Finset V) :
    (∑ j,criticalDissipativeOverlapCoeff X (Z j) (q j)*criticalDissipativeWeight r μ (Z j))≤
      κ*criticalDissipativeWeight r μ X := by
  let f (x : V) := Real.exp (-μ*r x)
  let A (j : J) (x : V) := if x∈Z j then q j*((Z j).card:ℝ)*Real.exp (μ*d j) else 0
  have hA (j : J) (x : V) : 0≤A j x := by
    dsimp [A]
    split
    · exact mul_nonneg (mul_nonneg (hq j) (by positivity)) (Real.exp_nonneg _)
    · rfl
  have hSingle (j : J) :
      criticalDissipativeOverlapCoeff X (Z j) (q j)*criticalDissipativeWeight r μ (Z j)≤
      ∑ x∈X,A j x*f x := by
    by_cases h : Disjoint X (Z j)
    · rw [criticalDissipativeOverlapCoeff,ite_eq_left h,zero_mul]
      exact Finset.sum_nonneg fun x _=>mul_nonneg (hA j x) (Real.exp_nonneg _)
    · obtain ⟨x,hx,hz⟩ := Finset.not_disjoint_iff.mp h
      rw [criticalDissipativeOverlapCoeff,ite_eq_right h]
      refine (mul_le_mul_of_nonneg_left
        (criticalDissipativeWeight_shell_le r μ (d j) hμ (Z j) x (hD j x hz)) (hq j)).trans ?_
      calc
        _ = A j x*f x := by dsimp [A,f]; rw [ite_eq_left hz]; ring
        _ ≤ _ := Finset.single_le_sum (f:=fun y=>A j y*f y) (fun y _=>mul_nonneg (hA j y) (Real.exp_nonneg _)) hx
  calc
    _ ≤ ∑ j,∑ x∈X,A j x*f x := Finset.sum_le_sum fun j _=>hSingle j
    _ = ∑ x∈X,(∑ j,A j x)*f x := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ x∈X,κ*f x :=
      Finset.sum_le_sum fun x _=>mul_le_mul_of_nonneg_right (hRows x) (Real.exp_nonneg _)
    _ = _ := by unfold criticalDissipativeWeight; rw [Finset.mul_sum]

theorem criticalDissipativeWeight_pays_initial (r : V→ℝ) (μ B : ℝ) (hB : 0≤B)
    (X Y : Finset V) (hr : ∀ x∈Y,r x=0) :
    (if Disjoint X Y then (0:ℝ) else B)≤B*criticalDissipativeWeight r μ X := by
  by_cases h : Disjoint X Y
  · rw [ite_eq_left h]
    exact mul_nonneg hB (Finset.sum_nonneg fun _ _=>Real.exp_nonneg _)
  · obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp h
    rw [ite_eq_right h]
    have hW := Finset.single_le_sum (f:=fun x=>Real.exp (-μ*r x))
      (fun _ _=>Real.exp_nonneg _) hx
    have hOne : 1≤criticalDissipativeWeight r μ X := by
      simpa [criticalDissipativeWeight,hr x hy] using hW
    exact (mul_one B).symm.trans_le (mul_le_mul_of_nonneg_left hOne hB)

/-- The finite-max overlap recurrence in spatial form. For the dark
lift set `b i t = ‖M_(X i) e^{tD}(B₀)‖`, and put the factor
`‖M_(X i)‖ ≤ 2` into `q j = 2‖Δ_j‖`. The recurrence, not
contractivity of the signed shell difference, is the analytic input. -/
theorem criticalDissipative_overlap_influence_bound [Fintype ι] [Nonempty ι] [Fintype J]
    (X : ι→Finset V) (hX : ∀ i,(X i).Nonempty) (target : J→ι)
    (r : V→ℝ) (μ κ B : ℝ) (hμ : 0≤μ) (hκ : 0≤κ) (hB : 0≤B)
    (q d : J→ℝ) (hq : ∀ j,0≤q j)
    (hD : ∀ j x,x∈X (target j) → ∀y∈X (target j),r x-r y≤d j)
    (hRows : ∀x,∑ j,(if x∈X (target j) then q j*((X (target j)).card:ℝ)*
      Real.exp (μ*d j) else 0)≤κ)
    (Y : Finset V) (hr : ∀x∈Y,r x=0) (b : ι→ℝ→ℝ)
    (hb : ∀i,Continuous (b i)) (hb₀ : ∀i t,0≤b i t)
    (hInit : ∀ i,b i 0≤ (if Disjoint (X i) Y then 0 else B))
    (hRec : ∀ i t,0≤t → b i t≤b i 0+
      ∑ j,criticalDissipativeOverlapCoeff (X i) (X (target j)) (q j)*
        ∫ s in (0:ℝ)..t,b (target j) s) (i : ι) (t : ℝ) (ht : 0≤t) :
    b i t≤B*criticalDissipativeWeight r μ (X i)*Real.exp (κ*t) := by
  exact critical_dissipative_weighted_finite_max
    (fun i=>criticalDissipativeWeight r μ (X i))
    (fun i=>criticalDissipativeWeight_pos r μ _ (hX i))
    b hb hb₀ target
    (fun i j=>criticalDissipativeOverlapCoeff (X i) (X (target j)) (q j))
    (fun i j=>criticalDissipativeOverlapCoeff_nonneg _ _ _ (hq j))
    κ B hκ
    (fun i => criticalDissipativeOverlap_weighted_row r μ κ hμ
      (X∘target) q d hq hD hRows (X i))
    (fun i=>(hInit i).trans (criticalDissipativeWeight_pays_initial r μ B hB (X i) Y hr))
    hRec i t ht

end TFIMCKG
