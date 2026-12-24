module

public import TFIMCKG.NewResults.Queries.Cross
public import TFIMCKG.NewResults.Queries.Target

/-!
# From spin covariance in the open half-slab to the critical comparison

All estimates are on finite meshes, with constants chosen before the
spatial volume. An arbitrary sequence of good refinements at each volume
suffices. The exponential rate may decrease to absorb the perimeter.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter

variable {K g c C : ℝ} {m N L : ℕ}

/-- Spatial covariance hypothesis on the actual positive transfer,
for every pinned set and signed field. Only boxes fitting in one chart
are needed, and only incoming times occur in the mixed derivative. -/
def MeshCovarianceEstimates (K g : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
    ∃ᶠ N : ℕ in atTop, ∀ (i : Site L) (j : ℕ), 4 ≤ j → 3*j < L →
      MeshPinnedDecay b K g ((2 * (m:ℝ))⁻¹ / N) (rodBoxInterior b i j) (rodBoxRing b i j)
        m N c C

private theorem exp_le_one_add_scaled {x D v : ℝ} (hD : 0 ≤ D) (hv : 0 ≤ v)
    (hv' : v ≤ 1) (hx : x ≤ D*v) :
    Real.exp x ≤ 1 + (1+D*Real.exp D)*v := by
  have h1 : (1-D*v)*Real.exp (D*v) ≤ 1 := by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(D*v))) (Real.exp_pos (D*v)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
    linarith only [he]
  have h2 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hD hv')) (mul_nonneg hD hv)
  exact (Real.exp_le_exp.mpr hx).trans (by linarith only [h1,h2,hv])

private theorem mesh_wall_constants (K : ℝ) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℕ,
      Real.exp (8*|K| * (8*|K| * (8*t)) * (C*Real.exp (-c*((t:ℝ)-2)))) ≤
        1 + A * Real.exp (-(c/2)*t) := by
  let D := 512*|K|^2*C*Real.exp (2*c)*(2/c)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨1+D*Real.exp D,by positivity,?_⟩
  intro t
  have hhalf : 0 < c/2 := by positivity
  refine exp_le_one_add_scaled hD (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hhalf.le) (Nat.cast_nonneg _))) ?_
  have ht : c/2*t ≤ Real.exp (c/2*t) := by linarith only [Real.add_one_le_exp (c/2*t)]
  calc
    _ = D * (c/2*t) * Real.exp (-c*t) := by
      unfold D
      rw [show -c*((t:ℝ)-2) = 2*c + -c*t by ring, Real.exp_add]
      field_simp
      ring
    _ ≤ D * Real.exp (c/2*t) * Real.exp (-c*t) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem meshHalfTime (hm : 0 < m) (hN : 0 < N) :
    (m:ℝ) * N * ((2 * (m:ℝ))⁻¹ / N) = 1 / 2 := by
  field_simp

theorem MeshCovarianceEstimates.wall (h : MeshCovarianceEstimates K g) (hg : 0 < g) :
    MeshWallEstimates K g := by
  intro m hm
  obtain ⟨c,C,hc,hC,H⟩ := h m hm
  obtain ⟨A,hA,ha⟩ := mesh_wall_constants K hc hC
  refine ⟨c/2,A,by positivity,hA,?_⟩
  intro L b hb r hr hL i
  refine ((H L b hb).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro N ⟨hp,hN⟩ j hj hle t ht
  exact (hp i j (by omega) (by omega)).wall hg (by positivity) hm hN hc hC
    (meshHalfTime hm hN) ht (ha t)

theorem tfim_rod_comparison_from_covariance_of_inputs (g : ℝ) (hg : 0 < g)
    (h : MeshCovarianceEstimates (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow (min 1 (rodHeatBathGap L b K g
        (by rcases hadm with h | h <;> omega) hg) / ((L : ℝ)^2 + 2)) C ≤
          tfimGaussianKMSGap L b K g :=
  tfim_rod_comparison_from_wall_of_inputs g hg (h.wall hg)

end TFIMCKG
