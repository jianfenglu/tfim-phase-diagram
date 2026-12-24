module
public import TFIMCKG.ExteriorThermalSourceCompression
public import TFIMCKG.ExteriorDoubledCutEnvelope

/-! Longer physical heat clocks preserve the compression bound.
One can therefore use a common clock on a parameter path, rather than
retuning the radius-dependent clock pointwise along the path. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

theorem exterior_doubled_heat_add {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ)
    (s t : ℝ) :
    exteriorDoubledHeatEuclidean hQ p (s+t) =
      exteriorDoubledHeatEuclidean hQ p s*exteriorDoubledHeatEuclidean hQ p t := by
  simp only [exterior_doubled_heat_eq_generator_exp]
  let A := EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n)
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ _
  let G : A := (gaussianVectorGenerator hQ p).toContinuousLinearMap
  change NormedSpace.exp (((s+t:ℝ):ℂ) • G)=
    NormedSpace.exp ((s:ℂ) • G)*NormedSpace.exp ((t:ℂ) • G)
  have hs : ((s:ℂ)+(t:ℂ)) • G=(s:ℂ) • G+(t:ℂ) • G := by
    ext1 v
    change ((s:ℂ)+(t:ℂ)) • G v=(s:ℂ) • G v+(t:ℂ) • G v
    rw [add_smul]
  have hC : Commute ((s:ℂ) • G) ((t:ℂ) • G) := by
    apply ContinuousLinearMap.ext
    intro v
    change (s:ℂ) • G ((t:ℂ) • G v)=(t:ℂ) • G ((s:ℂ) • G v)
    rw [map_smul,map_smul,smul_smul,smul_smul,mul_comm]
  rw [Complex.ofReal_add,hs]
  exact NormedSpace.exp_add_of_commute hC

theorem exterior_compression_antitone_in_time {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ)
    (hp : ∀i,(p i).IsHermitian) (hn : ∀i,‖p i‖≤1)
    (S : EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n))
    (s t : ℝ) (hst : s≤t) :
    let P u := exteriorDoubledHeatEuclidean hQ p u
    ‖P t*S*P t‖≤‖P s*S*P s‖ := by
  intro P
  let B := P (t-s)
  have hb : ‖B‖≤1 := by
    unfold B P
    rw [exterior_doubled_heat_eq_generator_exp]
    exact exterior_doubled_generator_semigroup_contraction hQ p hp hn _ (sub_nonneg.mpr hst)
  have hleft : P t=B*P s := by
    have h := exterior_doubled_heat_add hQ p (t-s) s
    rwa [sub_add_cancel] at h
  have hright : P t=P s*B := by
    have h := exterior_doubled_heat_add hQ p s (t-s)
    rwa [show s+(t-s)=t by ring] at h
  nth_rw 1 [hleft]
  nth_rw 1 [hright]
  rw [show B*P s*S*(P s*B)=B*(P s*S*P s)*B by noncomm_ring]
  calc
    _ ≤ (‖B‖*‖P s*S*P s‖)*‖B‖ :=
      (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
    _ ≤ (1*‖P s*S*P s‖)*1 := by gcongr <;> exact hb
    _ = _ := by ring

end TFIMCKG
