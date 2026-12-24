module
public import TFIMCKG.CriticalFaceBudget
public import TFIMCKG.CriticalPeriodicExit

/-! The manuscript's susceptibility route, separate from the ordered-side
Ding–Song–Sun argument. The mesh recursion and infinite-volume susceptibility
divergence are the two equilibrium inputs in this interface. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped BigOperators Classical Topology Interval

def criticalMeshMean (L n : ℕ) (b : Boundary) (K g : ℝ) (x y : Site L) : ℝ :=
  ((n:ℝ)+1)⁻¹ * ∑ t : Fin (n+1), fkCriticalMeshCorrelation L n b K g x y t

def criticalTimeMean (L : ℕ) (b : Boundary) (K g : ℝ) (x y : Site L) : ℝ :=
  ∫ u in (0 : ℝ)..1, tfimCriticalTraceCorrelation L b K g x y u

def criticalMeshSusceptibility (L n : ℕ) (b : Boundary) (K g : ℝ) (x : Site L) : ℝ :=
  ∑ y : Site L, criticalMeshMean L n b K g x y

def criticalTimeSusceptibility (L : ℕ) (b : Boundary) (K g : ℝ) (x : Site L) : ℝ :=
  ∑ y : Site L, criticalTimeMean L b K g x y

theorem criticalTimeMean_le_born (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) :
    criticalTimeMean L b K g x y ≤ Real.exp (2*g) * criticalBornCorrelation L b K g x y := by
  have hl : Tendsto (fun n => criticalMeshMean L n b K g x y) atTop
      (𝓝 (criticalTimeMean L b K g x y)) :=
    fkCriticalMeshAverage_tendsto_trace L b K g hK hg x y
  have heq : Tendsto (fun n => fkCriticalMeshCorrelation L n b K g x y 0) atTop
      (𝓝 (criticalBornCorrelation L b K g x y)) :=
    fkTrotterSameTimeConnection_tendsto L b K g hg x y
  apply le_of_tendsto_of_tendsto hl (heq.const_mul (Real.exp (2*g)))
  apply Eventually.of_forall
  intro n
  let C := Real.exp (2*g) * fkCriticalMeshCorrelation L n b K g x y 0
  unfold criticalMeshMean
  calc
    _ ≤ ((n:ℝ)+1)⁻¹ * ∑ _t : Fin (n+1), C :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun t _ => criticalMeshCorrelation_le_equalTime L n b K g hK hg x y t)
        (by positivity)
    _ = C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp

def criticalMeshExitCoeff (r n : ℕ) (K g : ℝ) : ℝ :=
  (((n:ℝ)+1)*Real.tanh (K/((n:ℝ)+1))) *
    ∑ e : CriticalSquareExit r,
      criticalMeshMean (2*r+1) n .free K g (criticalBoxCenter r) (criticalExitInner r e)

def criticalTimeExitCoeff (r : ℕ) (K g : ℝ) : ℝ :=
  K * ∑ e : CriticalSquareExit r,
    criticalTimeMean (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r e)

theorem criticalMeshExitCoeff_tendsto (r : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    Tendsto (fun n => criticalMeshExitCoeff r n K g) atTop (𝓝 (criticalTimeExitCoeff r K g)) :=
  (criticalMesh_tanh_strength_tendsto K).mul <|
    tendsto_finsetSum _ fun e _ => fkCriticalMeshAverage_tendsto_trace
      (2*r+1) .free K g hK hg (criticalBoxCenter r) (criticalExitInner r e)

theorem criticalMeshSusceptibility_tendsto (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (x : Site L) :
    Tendsto (fun n => criticalMeshSusceptibility L n b K g x) atTop
      (𝓝 (criticalTimeSusceptibility L b K g x)) :=
  tendsto_finsetSum _ fun y _ => fkCriticalMeshAverage_tendsto_trace L b K g hK hg x y

/-- Take the Trotter limit at each fixed torus before using susceptibility
divergence. No limit uniform in the outer volume is used. -/
theorem criticalTimeExit_ge_of_mesh_recursion (r : ℕ) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (x : ∀ L, Site (L+1))
    (hdiv : Tendsto (fun L => criticalTimeSusceptibility (L+1) .periodic K g (x L)) atTop atTop)
    (hmesh : ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      criticalMeshSusceptibility (L+1) n .periodic K g (x L) ≤
        ((2*r+1 : ℕ) : ℝ)^2 +
          criticalMeshExitCoeff r n K g * criticalMeshSusceptibility (L+1) n .periodic K g (x L)) :
    1 ≤ criticalTimeExitCoeff r K g := by
  apply critical_exit_coefficient_ge_one _ (((2*r+1:ℕ):ℝ)^2) _ hdiv
  filter_upwards [hmesh] with L hL
  have hχ := criticalMeshSusceptibility_tendsto (L+1) .periodic K g hK hg (x L)
  exact le_of_tendsto_of_tendsto hχ
    (((criticalMeshExitCoeff_tendsto r K g hK hg).mul hχ).const_add _) hL

/-- The manuscript's shell signal from the Simon–Lieb recursion and diverging
torus susceptibility, including the physical temporal-column loss. -/
theorem criticalFreeShell_of_mesh_recursion (K g : ℝ) (hK : 0 < K) (hg : 0 < g)
    (x : ∀ L, Site (L+1))
    (hdiv : Tendsto (fun L => criticalTimeSusceptibility (L+1) .periodic K g (x L)) atTop atTop)
    (hmesh : ∀ r : ℕ, 2 ≤ r → ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      criticalMeshSusceptibility (L+1) n .periodic K g (x L) ≤
        ((2*r+1 : ℕ) : ℝ)^2 +
          criticalMeshExitCoeff r n K g * criticalMeshSusceptibility (L+1) n .periodic K g (x L)) :
    ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      (1 / (8*K*Real.exp (2*g))) / ((r:ℝ)+1) ≤
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y := by
  apply criticalFreeShell_of_ordered_exit_sums K g hK (fun _ => K) tendsto_const_nhds
  intro r hr
  apply Eventually.of_forall
  intro _
  have h := criticalTimeExit_ge_of_mesh_recursion r K g hK.le hg x hdiv (hmesh r hr)
  unfold criticalTimeExitCoeff at h
  apply h.trans
  rw [mul_assoc]
  conv_rhs => rw [Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
    criticalTimeMean_le_born (2*r+1) .free K g hK.le hg (criticalBoxCenter r) (criticalExitInner r e)) hK.le

end TFIMCKG
