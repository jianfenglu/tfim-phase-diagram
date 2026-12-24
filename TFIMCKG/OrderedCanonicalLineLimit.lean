module
public import TFIMCKG.OrderedCanonicalLineResponse
public import TFIMCKG.OrderedLineField

/-! The actual canonical quantum line response is measurable and
uniformly bounded. Thus its integrated pressure fee tends to zero
from the single precise infinite-volume equilibrium limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

def orderedCanonicalMeshLineResponse (r M : ℕ) (K g t : ℝ) : ℝ :=
  orderedLocalGhostMeshMean M orderedRectBondSrc orderedRectBondDst
    (Sum.elim (orderedCanonicalLine r) (criticalExitInner r))
    (fun _ => K) (Sum.elim (fun _ => t) (fun _ => K)) g (criticalBoxCenter r) 0 -
  orderedLocalGhostMeshMean M orderedRectBondSrc orderedRectBondDst (orderedCanonicalLine r)
    (fun _ => K) (fun _ => t) g (criticalBoxCenter r) 0

theorem orderedCanonicalMeshLineResponse_tendsto (r : ℕ) (K g t : ℝ) (hg : 0 < g) :
    Tendsto (fun M => orderedCanonicalMeshLineResponse r M K g t) atTop
      (𝓝 (orderedCanonicalLineResponse r K g t)) :=
  orderedLocalLineResponse_tendsto orderedRectBondSrc orderedRectBondDst
    (Sum.elim (orderedCanonicalLine r) (criticalExitInner r)) (orderedCanonicalLine r)
    (fun _ => K) (Sum.elim (fun _ => t) (fun _ => K)) (fun _ => t) g hg (criticalBoxCenter r) (fun _ => 0)

theorem orderedCanonicalMeshLineResponse_continuous (r M : ℕ) (K g : ℝ) :
    Continuous (orderedCanonicalMeshLineResponse r M K g) :=
  (orderedLocalGhostMeshMean_continuous_line M orderedRectBondSrc orderedRectBondDst
    (Sum.elim (orderedCanonicalLine r) (criticalExitInner r)) (fun _ => K)
    (fun t => Sum.elim (fun _ => t) (fun _ => K))
    (fun q => by cases q <;> first | exact continuous_id | exact continuous_const) g (criticalBoxCenter r) 0).sub
  (orderedLocalGhostMeshMean_continuous_line M orderedRectBondSrc orderedRectBondDst
    (orderedCanonicalLine r) (fun _ => K) (fun t _ => t)
    (fun _ => continuous_id) g (criticalBoxCenter r) 0)

theorem orderedCanonicalMeshLineResponse_abs_le (r M : ℕ) (K g t : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (ht : 0 ≤ t) :
    |orderedCanonicalMeshLineResponse r M K g t| ≤ 1 := by
  have hp := orderedLocalGhostMeshMean_mem_Icc M orderedRectBondSrc orderedRectBondDst
    (Sum.elim (orderedCanonicalLine r) (criticalExitInner r)) (fun _ => K)
    (Sum.elim (fun _ => t) (fun _ => K)) g (criticalBoxCenter r) 0
    (fun _ => hK) (fun q => by cases q <;> first | exact ht | exact hK) hg
  have hf := orderedLocalGhostMeshMean_mem_Icc M orderedRectBondSrc orderedRectBondDst
    (orderedCanonicalLine r) (fun _ => K) (fun _ => t) g (criticalBoxCenter r) 0
    (fun _ => hK) (fun _ => ht) hg
  unfold orderedCanonicalMeshLineResponse
  exact abs_le.mpr ⟨by linarith [hp.1,hf.2], by linarith [hp.2,hf.1]⟩

theorem orderedCanonicalLineResponse_measurable (r : ℕ) (K g : ℝ) (hg : 0 < g) :
    Measurable (orderedCanonicalLineResponse r K g) :=
  measurable_of_tendsto_metrizable (fun M => (orderedCanonicalMeshLineResponse_continuous r M K g).measurable)
    (tendsto_pi_nhds.mpr fun t => orderedCanonicalMeshLineResponse_tendsto r K g t hg)

theorem orderedCanonicalLineResponse_abs_le (r : ℕ) (K g t : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (ht : 0 ≤ t) :
    |orderedCanonicalLineResponse r K g t| ≤ 1 := by
  have h := (isClosed_Iic.preimage (continuous_abs : Continuous (fun x : ℝ => |x|))).mem_of_tendsto
    (orderedCanonicalMeshLineResponse_tendsto r K g t hg)
    (Eventually.of_forall fun M => orderedCanonicalMeshLineResponse_abs_le r M K g t hK hg ht)
  exact h

/-- The only non-finite input is the true pointwise equilibrium limit
for the original radius-r box line response, at positive strengths. -/
theorem orderedCanonicalLineResponse_integral_tendsto (K g u : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (hu : 0 ≤ u)
    (h : ∀ t ∈ Set.Ioc (0:ℝ) u,
      Tendsto (fun r => orderedCanonicalLineResponse r K g t) atTop (𝓝 0)) :
    Tendsto (fun r => ∫ t in (0:ℝ)..u, orderedCanonicalLineResponse r K g t) atTop (𝓝 0) :=
  tendsto_orderedLineResponse_integral u hu (fun r s => orderedCanonicalLineResponse r K g s)
    (fun r => orderedCanonicalLineResponse_measurable r K g hg)
    (fun r t ht => (orderedCanonicalLineResponse_abs_le r K g t hK hg ht.1.le).trans (by norm_num)) h

end TFIMCKG
