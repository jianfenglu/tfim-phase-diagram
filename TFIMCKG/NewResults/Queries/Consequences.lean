module

public import TFIMCKG.NewResults.Queries.Wall
public import TFIMCKG.NewResults.Queries.Passage
public import TFIMCKG.NewResults.Queries.FlipLimit
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# From exponential decay of wall influence to the two positive estimates

Only two distances need to be used. A fixed large distance makes the
failure probability small enough for the local query argument. The full
clipping radius gives the exponentially small terminal error.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter

variable {L m N r t : ℕ} {b : Boundary} {K g A c : ℝ} {i : Site L}

/-- Exponential decay for changes on the sphere of any radius at least four.
The same constants apply to every center inside each spatial chart. -/
def MeshWallDecay (b : Boundary) (K g : ℝ) (m N : ℕ) (c A : ℝ) (i : Site L) (r : ℕ) : Prop :=
  ∀ t : ℕ, 4 ≤ t →
    MeshWallComparison b K g ((2 * (m:ℝ))⁻¹ / N) (rodBoxInterior b i r) (rodBoxRing b i r)
      m N t (A * Real.exp (-c*t))

/-- The permissible failure probability decreases quadratically with
the ball radius. Any strictly positive exponential rate suffices. -/
theorem exists_mesh_query_radius (hc : 0 < c) (A : ℝ) :
    ∃ t : ℕ, 4 ≤ t ∧ A * Real.exp (-c*t) ≤ 1 / (16 * (queryDegree t : ℝ)) := by
  have hx : Tendsto (fun n : ℕ => c * ((n:ℝ)+1)) atTop atTop :=
    (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hlim : Tendsto (fun n : ℕ => (A * Real.exp (-c*n)) * (16 * (queryDegree n : ℝ)))
      atTop (nhds 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx).const_mul
      (64*A*Real.exp c / c^2)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, queryDegree, Nat.cast_pow, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    rw [show -(c*((n:ℝ)+1)) = -c*n + -c by ring, Real.exp_add, Real.exp_neg c]
    field_simp
    ring
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop 4).and (hlim.eventually_lt_const zero_lt_one)).exists
  have hd : 0 < queryDegree n := one_le_queryDegree n
  exact ⟨n,hn,(le_div_iff₀ (by positivity)).mpr h.le⟩

theorem MeshWallDecay.flip (hw : MeshWallDecay b K g m N c A i r)
    (hg : 0 < g) (hm : 0 < m) (hN : 0 < N) (hc : 0 < c) (hA : 0 < A) (hr : 4 ≤ r)
    (hfull : let U := (meshSlice L b K g ((2 * (m:ℝ))⁻¹ / N) ^ N)^m
             ∀ y x, ‖U (flip i y) x / U y x‖ ≤ tfimPairRatioBound K g + 1) :
    MeshRatioControl b K g m N c ((1+A)*(tfimPairRatioBound K g + 1)) i r := by
  let h := (2 * (m:ℝ))⁻¹ / N
  have hh : 0 < h := by unfold h; positivity
  have hb := tfimPairRatioBound_pos K hg
  have H (y x : SpinConfig (Site L)) :=
    meshConditionalFlip_compare b K g h hg hh hm hN (rodBoxRing_disjoint b i r)
      (rodBoxInterior_touchedBonds_subset b i r) (rodBoxInterior_self b i (by omega : 0 < r))
      (show 1 ≤ 1 + A * Real.exp (-c*r) from le_add_of_nonneg_right (by positivity))
      y x ((hw r hr).ratio hg hh hm hN (rodBoxInterior_self b i (by omega))
        (fun j => mem_rodBoxRing.mp j.property) y x)
  constructor
  · intro w y x
    refine (H y x w).1.trans (mul_le_mul ?_ (hfull y x) (norm_nonneg _) (by positivity))
    exact add_le_add_right (mul_le_of_le_one_right hA.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))) _
  intro w y x
  have he := (H y x w).2
  rw [add_sub_cancel_left] at he
  refine he.trans ?_
  rw [mul_right_comm (1+A)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (Real.exp_pos _).le) (hfull y x) (norm_nonneg _) (by positivity)

theorem MeshWallDecay.shell (hw : MeshWallDecay b K g m N c A i r)
    (hg : 0 < g) (hm : 0 < m) (hN : 0 < N) (ht : 4 ≤ t)
    (hsmall : A * Real.exp (-c*t) ≤ 1 / (16 * (queryDegree t : ℝ)))
    (hs : MeshShield b K g ((2 * (m:ℝ))⁻¹ / N)
      (rodBoxInterior b i r) (rodBoxRing b i r) m N t) :
    MeshShellControl b K g m N t (A * Real.exp (-c*t)) i r := by
  have hd : (1:ℝ) ≤ queryDegree t := by exact_mod_cast one_le_queryDegree t
  exact (hw t ht).minorize hg (by positivity) hm hN (by omega)
    (hsmall.trans (div_le_self zero_le_one (by linarith))) hs

/-- The constants are required only on boxes fitting in a spatial chart.
The boundary of a free box is clipped. The mesh threshold is local to
one finite volume and the finite family of radii being compared. -/
def MeshWallEstimates (K g : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
    ∀ (L : ℕ) (b : Boundary), ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
    ∀ r : ℕ, 4 ≤ r → 6*r < L → ∀ i : Site L,
    ∃ᶠ N : ℕ in atTop, ∀ j, r ≤ j → j ≤ 2*r → MeshWallDecay b K g m N c A i j

end TFIMCKG
