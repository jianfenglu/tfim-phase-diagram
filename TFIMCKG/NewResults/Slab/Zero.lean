module

public import TFIMCKG.NewResults.Slab.Normalization
public import TFIMCKG.NewResults.Queries.Decay
public import TFIMCKG.NewResults.Assembly.Critical

/-!
# Signed, pinned mesh covariance from zero-field slab decay

Appendix L.1.3, p. 155, L5729. Apply the finite DSS input after fixing
time faces and every prescribed rod. The passage back to the mesh
preserves the decay constants, including for coincident times.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter

variable {L m N n : ℕ} {S B : Finset (Site L)} {b : Boundary} {K g h c C : ℝ}

/-- Two-point estimate on the unpinned Ising graph, with open time. -/
def SlabZeroDecay (b : Boundary) (K g h : ℝ) (S : Finset (Site L)) (n : ℕ)
    (c C : ℝ) : Prop :=
  ∀ (i j : ↥S) (u v : Fin (n+1)),
    slabTwoPoint b S n K g h (i.val,u) (j.val,v) ≤
      C * Real.exp (-c * rodBoxDistance b i.val j.val)

theorem SlabZeroDecay.pinned (h₀ : SlabZeroDecay b K g h S (m*N) c C)
    (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (hK : 0 ≤ K) (hg : 0 < g) (hh : 0 < h) (hm : 0 < m) (hN : 0 < N) :
    MeshPinnedDecay b K g h S B m N c C := by
  intro P z hp A D p q M M' hA hD r _ t _ i j u v a d
  obtain ⟨x₀,hx₀⟩ := exists_slabLegal hg hh hp
  obtain ⟨e,H,hH⟩ := slabFields hA hD r t
  let : Nonempty (FKTrotterVertex L (m*N)) := ⟨(i.val,0)⟩
  rw [tiltedLaw_slab_cov b K hg hh hm hN hx₀ hH]
  simp only [slabRead_succ]
  exact (abs_disorderedLawCov_hardPinWeight_le hDSS
    (slabSrc (b := b) (S := S) (n := m*N)) slabDst (slabCoupling K g h) H
    (slabCoupling_nonneg hK hg hh) (slabFixed P _) (slabWrite z x₀)
    (i.val,(finProdFinEquiv (u,a)).succ) (j.val,(finProdFinEquiv (v,d)).succ)).trans
    (h₀ i j _ _)

/-- For each fragment count choose common constants, then unbounded
refinements at each volume, simultaneous over all local interiors. -/
def SlabZeroEstimates (K g : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
    ∃ᶠ N : ℕ in atTop, ∀ (i : Site L) (j : ℕ), 4 ≤ j → 3*j < L →
      SlabZeroDecay b K g ((2 * (m:ℝ))⁻¹ / N) (rodBoxInterior b i j) (m*N) c C

theorem SlabZeroEstimates.covariance (h₀ : SlabZeroEstimates K g)
    (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (hK : 0 ≤ K) (hg : 0 < g) : MeshCovarianceEstimates K g := by
  intro m hm
  obtain ⟨c,C,hc,hC,H⟩ := h₀ m hm
  refine ⟨c,C,hc,hC,?_⟩
  intro L b hb
  refine ((H L b hb).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro N ⟨hp,hN⟩ i j hj hL
  exact (hp i j hj hL).pinned hDSS hK hg (by positivity) hm hN

theorem tfim_rod_comparison_from_zero_of_inputs (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g) (h₀ : SlabZeroEstimates (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow (min 1 (rodHeatBathGap L b K g
        (by rcases hadm with h | h <;> omega) hg) / ((L : ℝ)^2 + 2)) C ≤
          tfimGaussianKMSGap L b K g :=
  tfim_rod_comparison_from_covariance_of_inputs g hg
    (h₀.covariance hDSS (tfimThermalCriticalCoupling_nonneg g) hg)

end TFIMCKG
