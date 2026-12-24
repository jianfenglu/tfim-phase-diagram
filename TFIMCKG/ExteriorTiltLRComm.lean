module
public import TFIMCKG.ExteriorLRGibbsFlow

/-! Commute a screened transport source past the transported observation
projector. Exact doubled support is used only for the two cuts, not for
the actual operators. This gives the far-source forcing in (6.5) prior
to summing the stretched tail and supplies the corresponding commutator
adapter needed in (6.6). -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator

def exteriorTiltCLMComm {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ExteriorLROp ι) : ExteriorLROp ι :=
  A*B-B*A

theorem exterior_tilt_clm_comm_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ExteriorLROp ι) :
    ‖exteriorTiltCLMComm A B‖≤2*‖A‖*‖B‖ := by
  unfold exteriorTiltCLMComm
  exact (norm_sub_le ..).trans (by nlinarith only [norm_mul_le A B,norm_mul_le B A])

theorem exterior_tilt_clm_comm_cut_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B P Q : ExteriorLROp ι) (X Y : Set ι)
    (hXY : Disjoint X Y)
    (hP : exteriorDoubledLocalCLM X P) (hQ : exteriorDoubledLocalCLM Y Q)
    (e f : ℝ) (he : ‖A-P‖≤e) (hf : ‖B-Q‖≤f) :
    ‖exteriorTiltCLMComm A B‖≤2*(e*‖B‖+(‖A‖+e)*f) := by
  have hh := exterior_lr_doubled_local_disjoint_commute hXY hP hQ
  have heq : exteriorTiltCLMComm A B =
      exteriorTiltCLMComm (A-P) B + exteriorTiltCLMComm P (B-Q) := by
    unfold exteriorTiltCLMComm
    rw [sub_mul,mul_sub,mul_sub,sub_mul,hh.eq]
    abel
  have hp : ‖P‖≤‖A‖+e := calc
    _ = ‖A-(A-P)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖A‖+‖A-P‖ := norm_sub_le ..
    _ ≤ _ := add_le_add le_rfl he
  have hf₀ : 0≤f := (norm_nonneg _).trans hf
  have he₀ : 0≤e := (norm_nonneg _).trans he
  rw [heq]
  apply (norm_add_le ..).trans
  have h₁ := (exterior_tilt_clm_comm_norm (A-P) B).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (norm_nonneg _))
  have h₂ := (exterior_tilt_clm_comm_norm P (B-Q)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hf (norm_nonneg _) (by positivity))
  nlinarith only [h₁,h₂]

/-- Finite-label anchored geometry: both open radius r balls are disjoint
as soon as their centers are 2r apart. The site distance is the same one
used in the verified TFIM two-way flow theorem. -/
theorem exterior_tilt_disjoint_equal_ball {L : ℕ} (b : Boundary) (i x : Site L)
    (r : ℕ) (hr : 2*r≤(tfimCutGraph L b).dist i x) :
    Disjoint (spinLightConeBall b i r:Set (Site L)) (spinLightConeBall b x r:Set (Site L)) := by
  rw [Set.disjoint_left]
  intro y hy hz
  have h₁ := (mem_spinLightConeBall_iff_dist b i y r).mp hy
  have h₂ := (mem_spinLightConeBall_iff_dist b x y r).mp hz
  have h₃ := (tfimCutGraph_reachable b i y).dist_triangle_left x
  rw [SimpleGraph.dist_comm (u:=y) (v:=x)] at h₃
  omega

/-- A screened anchored term against the actually transported on-site
projection. Both cut witnesses use the same open radius. The site-pair
frequency multiplicity and exterior tilt never enter this local comparison. -/
theorem exterior_tilt_transport_source_commutator {L : ℕ} (b : Boundary)
    (i x : Site L) (r : ℕ) (hr₀ : 0<r) (hr : 2*r≤(tfimCutGraph L b).dist i x)
    (U : ℝ→ExteriorLROp (Site L)) (n A P : ExteriorLROp (Site L))
    (hn : exteriorDoubledLocalCLM ({i}:Set (Site L)) n)
    (hP : exteriorDoubledLocalCLM (spinLightConeBall b x r:Set (Site L)) P)
    (C a e : ℝ) (hU : exteriorLRBothOrientations L b U C a)
    (hAP : ‖A-P‖≤e)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let D := U t*n*star (U t)
    ‖exteriorTiltCLMComm A D‖≤2*(e*‖D‖+(‖A‖+e)*
      (C*‖n‖*Real.exp (-a*Real.sqrt (Real.sqrt (r:ℝ))))) := by
  intro D
  have hh := hU ({i}:Finset (Site L)) r hr₀ n (by simpa using hn) t ht true
  let Z := spinLightConeBall b i r
  let Q := exteriorLRPairedTwirl Z D
  have hZ : exteriorLRSpinNeighborhood b {i} r=Z := by simp [exteriorLRSpinNeighborhood,Z]
  have hQ : exteriorDoubledLocalCLM (Z:Set (Site L)) Q := by
    simpa only [ite_true,hZ] using hh.1
  have hDQ : ‖D-Q‖≤C*‖n‖*Real.exp (-a*Real.sqrt (Real.sqrt (r:ℝ))) := by
    simpa only [ite_true,hZ,Finset.card_singleton,Nat.cast_one,mul_one] using hh.2
  exact exterior_tilt_clm_comm_cut_bound A D P Q _ _
    (exterior_tilt_disjoint_equal_ball b i x r hr).symm hP hQ _ _ hAP hDQ

end TFIMCKG
