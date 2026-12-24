module
public import TFIMCKG.DisorderedPathMeshFlip
public import TFIMCKG.DisorderedPinnedGridInfluence
/-! The physical tilted single-site worldline law on a fine mesh and its
observable conditional expectation given the sampled spins. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Classical

variable {m n : ℕ} [NeZero m]
private local instance : NeZero (m*(n+1)) := ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩

def disorderedColumnLaw (δ : ℝ) (a : Fin (m*(n+1))→ℝ) (v : Fin (m*(n+1))→Bool) : ℝ :=
  disorderedColumnTiltedWeight δ a v / (∑ w,disorderedColumnTiltedWeight δ a w)

theorem disorderedColumnWeight_pos (δ : ℝ) (hδ : 0<δ) (a : Fin (m*(n+1))→ℝ) (v : Fin (m*(n+1))→Bool) :
    0<disorderedColumnTiltedWeight δ a v := by
  apply mul_pos _ (Real.exp_pos _)
  exact Finset.prod_pos (fun i _=>by
    change 0<transverseKernelFactor δ (v i) (v (i+1))
    unfold transverseKernelFactor
    split
    · exact Real.cosh_pos _
    · exact Real.sinh_pos_iff.mpr hδ)

theorem disorderedColumnLaw_law (δ : ℝ) (hδ : 0<δ) (a : Fin (m*(n+1))→ℝ) :
    disorderedFiniteLaw (disorderedColumnLaw δ a) :=
  disorderedSpinNormalized_law _ (disorderedColumnWeight_pos δ hδ a)

def disorderedColumnGrid (v : Fin (m*(n+1))→Bool) (j : Fin m) : Bool :=
  v (disorderedTimeIndex j 0)

theorem disorderedColumnGrid_chart (σ : Fin m→Bool) (w : Fin m→Fin n→Bool) :
    disorderedColumnGrid (disorderedPathChart σ w)=σ := by
  funext j
  simp [disorderedColumnGrid,disorderedPathChart_index]

def disorderedColumnChartEquiv : ((Fin m→Bool)×(Fin m→Fin n→Bool))≃(Fin (m*(n+1))→Bool) :=
  Equiv.ofBijective (fun p=>disorderedPathChart p.1 p.2) disorderedPathChart_bijective

theorem disorderedColumnLaw_sum_chart (δ : ℝ) (a : Fin (m*(n+1))→ℝ)
    (F : (Fin (m*(n+1))→Bool)→ℝ) :
    disorderedLawMean (disorderedColumnLaw δ a) F =
       ∑ σ : Fin m→Bool, ∑ w : Fin m→Fin n→Bool,
         disorderedColumnLaw δ a (disorderedPathChart σ w)*F (disorderedPathChart σ w) := by
  unfold disorderedLawMean
  rw [← Fintype.sum_equiv (disorderedColumnChartEquiv (m:=m) (n:=n)) _ _
    (fun z=>show disorderedColumnLaw δ a (disorderedPathChart z.1 z.2)*F (disorderedPathChart z.1 z.2) = _
      from rfl),Fintype.sum_prod_type]

theorem disorderedColumnGridMass_row (δ : ℝ) (a : Fin (m*(n+1))→ℝ) (σ : Fin m→Bool) :
    disorderedFiniteMarginal (disorderedColumnLaw δ a) disorderedColumnGrid σ =
      ∑ w : Fin m→Fin n→Bool, disorderedColumnLaw δ a (disorderedPathChart σ w) := by
  unfold disorderedFiniteMarginal
  rw [← Fintype.sum_equiv (disorderedColumnChartEquiv (m:=m) (n:=n))
    (fun z=>if z.1=σ then disorderedColumnLaw δ a (disorderedPathChart z.1 z.2) else 0) _
    (fun z=>by
      have h : disorderedColumnChartEquiv (m:=m) (n:=n) z = disorderedPathChart z.1 z.2 := rfl
      simp only [h,disorderedColumnGrid_chart]),Fintype.sum_prod_type]
  have hRow (σ' : Fin m→Bool) :
      (∑ w : Fin m→Fin n→Bool, if σ'=σ then disorderedColumnLaw δ a (disorderedPathChart σ' w) else 0)=
        if σ'=σ then ∑ w : Fin m→Fin n→Bool, disorderedColumnLaw δ a (disorderedPathChart σ' w) else 0 := by
    by_cases he : σ'=σ <;> simp [he]
  simp_rw [hRow,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem disorderedColumnPath_eq_grid_times_bridge (δ : ℝ) (hδ : 0<δ)
    (a : Fin (m*(n+1))→ℝ) (σ : Fin m→Bool) (w : Fin m→Fin n→Bool) :
    disorderedColumnLaw δ a (disorderedPathChart σ w) =
      disorderedFiniteMarginal (disorderedColumnLaw δ a) disorderedColumnGrid σ *
      disorderedStructuredTiltedBridges m n δ σ (disorderedTimeInteriorField a) w := by
  rw [disorderedColumnGridMass_row,←disorderedColumnTiltedWeight_conditional δ hδ]
  unfold disorderedColumnLaw
  rw [←Finset.sum_div]
  have hW : (∑ z : Fin m→Fin n→Bool,disorderedColumnTiltedWeight δ a (disorderedPathChart σ z)) ≠0 :=
    (Finset.sum_pos (fun z _=>disorderedColumnWeight_pos δ hδ a _) ⟨fun _ _=>false,Finset.mem_univ _⟩).ne'
  field_simp

theorem disorderedColumnLaw_flip_mean (δ : ℝ) (hδ : 0≤δ)
    (a : Fin (m*(n+1))→ℝ) (K : ℝ)
    (ha : ∀ i,|a i|≤4*K/((m:ℝ)*(n+1))) :
    disorderedLawMean (disorderedColumnLaw δ a) disorderedCyclicFlip ≤
      Real.exp (8*K) * (((m:ℝ)*(n+1)*δ) * Real.tanh ((m:ℝ)*(n+1)*δ)) := by
  have h (N : ℕ) [NeZero N] (A : (Fin N→Bool)→ℝ) (hA : ∀ v,|A v|≤4*K) :
      (∑ w : Fin N→Bool,
        ((∏ i,disorderedSingleSpinTransfer δ (w i) (w (i+1)))*Real.exp (A w) /
        (∑ v : Fin N→Bool,(∏ i,disorderedSingleSpinTransfer δ (v i) (v (i+1)))*Real.exp (A v))) *
          disorderedCyclicFlip w) ≤ Real.exp (8*K)*(((N:ℝ)*δ)*Real.tanh ((N:ℝ)*δ)) := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ M =>
      let q := disorderedCircleReference M δ
      have hh := disorderedCircleTilt_flip_mean M δ hδ A (4*K) hA
      rw [show (2:ℝ)*(4*K)=8*K by ring] at hh
      simp only [Nat.cast_succ] at ⊢
      apply le_trans _ hh
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      unfold disorderedBridgeTilt disorderedBridgeNormalizer
      change _ = (disorderedCircleWeight δ w/(2*Real.cosh (((M:ℝ)+1)*δ)) * Real.exp (A w)) /
        (∑ v,disorderedCircleWeight δ v/(2*Real.cosh (((M:ℝ)+1)*δ))*Real.exp (A v))
      simp_rw [div_mul_eq_mul_div,←Finset.sum_div]
      rw [div_div_div_cancel_right₀ (by positivity : (2*Real.cosh (((M:ℝ)+1)*δ))≠0)]
      rfl
  have hh := h (m*(n+1)) (disorderedTimeFineField a) (disorderedTimeFineField_bound a K ha)
  push_cast at hh
  exact hh

end TFIMCKG
