module
public import TFIMCKG.OrderedActualPoissonSignedEnvelope
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Cylinder-to-conditional thermodynamic passage. Convergence is only
requested for the two cylinder-tested local observables that occur in
the finite-volume exact identity. No thermodynamic existence or strong
global convergence is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- A generating family of exterior cylinders suffices. Including the
universal cylinder ensures equality of the total integrals. -/
theorem orderedCylinderLimit_condExp
    (μs : ℕ→Measure Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (outside : MeasurableSpace Ω) (hSub : outside≤m₀)
    (C : Set (Set Ω)) (hC : outside=MeasurableSpace.generateFrom C)
    (hPi : IsPiSystem C) (hUniv : Set.univ∈C)
    (F Q : Ω→ℝ) (hF : Integrable F μ) (hQ : Integrable Q μ)
    (hQm : AEStronglyMeasurable[outside] Q μ)
    (hFin : ∀ A∈C,∀ᶠ n in atTop,(∫w in A,Q w ∂μs n)=(∫w in A,F w ∂μs n))
    (hLimF : ∀ A∈C,Tendsto (fun n=>∫w in A,F w ∂μs n) atTop (𝓝 (∫w in A,F w ∂μ)))
    (hLimQ : ∀ A∈C,Tendsto (fun n=>∫w in A,Q w ∂μs n) atTop (𝓝 (∫w in A,Q w ∂μ))) :
    MeasureTheory.condExp (m₀:=m₀) outside μ F =ᵐ[μ] Q := by
  have hcyl (A : Set Ω) (hA : A∈C) : (∫w in A,Q w ∂μ) = (∫w in A,F w ∂μ) := by
    refine tendsto_nhds_unique (hLimQ A hA) ((hLimF A hA).congr' ?_)
    filter_upwards [hFin A hA] with n hn
    exact hn.symm
  have hTotal : (∫w,Q w ∂μ)=(∫w,F w ∂μ) := by simpa only [Measure.restrict_univ] using hcyl _ hUniv
  have hall (A : Set Ω) (hA : MeasurableSet[outside] A) :
      (∫w in A,Q w ∂μ) = (∫w in A,F w ∂μ) := by
    refine MeasurableSpace.induction_on_inter (m:=outside)
      (C:=fun A _ => (∫w in A,Q w ∂μ) = (∫w in A,F w ∂μ))
      hC hPi (by simp) (fun t ht=>hcyl t ht) ?_ ?_ A hA
    · intro t htm ht
      have htQ := integral_add_compl (hSub t htm) hQ
      have htF := integral_add_compl (hSub t htm) hF
      linarith only [htQ,htF,hTotal,ht]
    · intro A hd hAm hAi
      have hMeas : ∀ i,@MeasurableSet Ω m₀ (A i) := fun i=>hSub _ (hAm i)
      rw [integral_iUnion hMeas hd hQ.integrableOn,integral_iUnion hMeas hd hF.integrableOn]
      exact tsum_congr hAi
  let _ : IsFiniteMeasure (μ.trim hSub) := isFiniteMeasure_trim hSub
  exact (ae_eq_condExp_of_forall_setIntegral_eq hSub hF (fun _ _ _=>hQ.integrableOn)
    (fun A hA _=>hall A hA) hQm).symm

/-- Precisely the tests required for a signed local DLR density.
Bare convergence of single-time marginals is not used in place of the
exterior-cylinder weighted convergence of the actual density kernel. -/
theorem orderedNearestNeighborWorldlineDLR_of_cylinderLimit
    {V E H : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype H]
    {A : Type*} [MeasurableSpace A]
    (μs : ℕ→Measure Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (outside : MeasurableSpace Ω) (hSub : outside≤m₀)
    (C : Set (Set Ω)) (hC : outside=MeasurableSpace.generateFrom C)
    (hPi : IsPiSystem C) (hUniv : Set.univ∈C)
    (ν : Measure A) (path : A→V→ℝ→Bool) (s d : E→V) (h : H→V)
    (K : ℝ) (ext : Ω→H→ℝ→Bool)
    (Fglobal : Ω→ℝ) (F : A→ℝ)
    (hF : Integrable Fglobal μ) :
    let Q := fun w=>orderedWorldlineTiltMean ν
      (fun a=>orderedWorldlineSignedEnergy s d h K (path a) (ext w)) F
    Integrable Q μ → AEStronglyMeasurable[outside] Q μ →
    (∀ B∈C,∀ᶠ n in atTop,(∫w in B,Q w ∂μs n)=(∫w in B,Fglobal w ∂μs n)) →
    (∀ B∈C,Tendsto (fun n=>∫w in B,Fglobal w ∂μs n) atTop (𝓝 (∫w in B,Fglobal w ∂μ))) →
    (∀ B∈C,Tendsto (fun n=>∫w in B,Q w ∂μs n) atTop (𝓝 (∫w in B,Q w ∂μ))) →
    OrderedNearestNeighborWorldlineDLR (m₀:=m₀) μ outside ν path s d h K ext Fglobal F := by
  dsimp only
  intro hQ hm hFin hLF hLQ
  unfold OrderedNearestNeighborWorldlineDLR
  exact orderedCylinderLimit_condExp (m₀:=m₀) μs μ outside hSub C hC hPi hUniv Fglobal _ hF hQ hm hFin hLF hLQ

end TFIMCKG
