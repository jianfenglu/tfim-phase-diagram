module

public import TFIMCKG.NewResults.Slab.Support

/-!
# Normalization of signed tilts after fixing rods

The tilt supplies a constant and one signed field per slab vertex.
The support bijection carries every weighted sum, so the constants
from the tilt and from the time kernel cancel in every expectation.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {L m N : ℕ} {S B : Finset (Site L)} {P : Finset ↥S}
  {z : MeshQuery S B m N} {x₀ : MeshInterior S m N}
  {g h r t d : ℝ} {A D : MeshInterior S m N → ℝ} {H : FKTrotterVertex L (m*N) → ℝ}

/-- The exact Ising weight including fixed exterior spins, time faces
and interior rods already revealed. -/
def slabPinWeight (b : Boundary) (K g h : ℝ) (P : Finset ↥S)
    (z : MeshQuery S B m N) (x₀ : MeshInterior S m N) (H : FKTrotterVertex L (m*N) → ℝ) :=
  hardPinWeight (slabSrc (b := b) (S := S) (n := m*N))
    slabDst (slabCoupling K g h) H (slabFixed P (m*N)) (slabWrite z x₀)

theorem sum_tiltedWeight_slab (b : Boundary) (K : ℝ) (hg : 0 < g) (hh : 0 < h)
    (hm : 0 < m) (hN : 0 < N) (hx₀ : SlabLegal P z x₀)
    (hH : ∀ s, r * A (slabRead S m N s) + t * D (slabRead S m N s) =
      d + ∑ i, H i * spin (s i)) (F : MeshInterior S m N → ℝ) :
    ∑ x, tiltedWeight (meshPinnedWeight b K g h P z) A D r t x * F x =
    ((trotterTemporalPrefactor (h*g) ^ (m*N)) ^ S.card * Real.exp d) *
      ∑ s, slabPinWeight b K g h P z x₀ H s * F (slabRead S m N s) := by
  let X := Finset.univ.filter (SlabLegal P z)
  let Y := Finset.univ.filter fun s : SpinConfig (FKTrotterVertex L (m*N)) =>
    ∀ a ∈ slabFixed P (m*N), s a = slabWrite z x₀ a
  have hX : ∀ x, x ∈ X ↔ SlabLegal P z x := fun x =>
    by simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
  have hY : ∀ s, s ∈ Y ↔ ∀ a ∈ slabFixed P (m*N), s a = slabWrite z x₀ a :=
    fun s => by simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
  have h₁ : ∑ x ∈ X, tiltedWeight (meshPinnedWeight b K g h P z) A D r t x * F x =
      ∑ x, tiltedWeight (meshPinnedWeight b K g h P z) A D r t x * F x := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
    have hw := not_lt.mp (mt (meshPinnedWeight_pos_iff b K hg hh P z x).mp (mt (hX x).mpr hx))
    rw [tiltedWeight, le_antisymm hw (meshPinnedWeight_nonneg b K g h hg hh P z x),
      zero_mul, zero_mul]
  have h₂ : ∑ s ∈ Y, slabPinWeight b K g h P z x₀ H s * F (slabRead S m N s) =
      ∑ s, slabPinWeight b K g h P z x₀ H s * F (slabRead S m N s) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
    rw [slabPinWeight, hardPinWeight, ite_eq_right (mt (hY s).mpr hs), zero_mul]
  rw [← h₁, ← h₂, Finset.mul_sum]
  refine Finset.sum_nbij' (slabWrite z) (slabRead S m N)
    (fun x hx => (hY _).mpr (slabWrite_fixed hm hN hx₀ ((hX _).mp hx)))
    (fun s hs => (hX _).mpr (slabRead_legal hm hN hx₀ ((hY _).mp hs)))
    (fun x hx => slabRead_slabWrite hm hN ((hX _).mp hx))
    (fun s hs => slabWrite_slabRead hm hN hx₀ ((hY _).mp hs)) ?_
  intro x hx
  have hl := (hX x).mp hx
  have hf := hH (slabWrite z x)
  rw [slabRead_slabWrite hm hN hl] at hf
  rw [slabRead_slabWrite hm hN hl, tiltedWeight, meshPinnedWeight_slabWrite b K hg hh hm hN hl,
    hf, Real.exp_add, slabPinWeight, hardPinWeight, ite_eq_left (slabWrite_fixed hm hN hx₀ hl),
    disorderedIsingWeight, slabWeight]
  ring

theorem tiltedLaw_slab_mean (b : Boundary) (K : ℝ) (hg : 0 < g) (hh : 0 < h)
    (hm : 0 < m) (hN : 0 < N) (hx₀ : SlabLegal P z x₀)
    (hH : ∀ s, r * A (slabRead S m N s) + t * D (slabRead S m N s) =
      d + ∑ i, H i * spin (s i)) (F : MeshInterior S m N → ℝ) :
    disorderedLawMean (tiltedLaw (meshPinnedWeight b K g h P z) A D r t) F =
    disorderedLawMean (disorderedSpinNormalized (slabPinWeight b K g h P z x₀ H))
      (fun s => F (slabRead S m N s)) := by
  have hZ := sum_tiltedWeight_slab b K hg hh hm hN hx₀ hH (fun _ => 1)
  simp only [mul_one] at hZ
  have hc : (trotterTemporalPrefactor (h*g) ^ (m*N)) ^ S.card * Real.exp d ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (trotterTemporalPrefactor_pos _).ne'))
      (Real.exp_ne_zero _)
  rw [disorderedLawMean_tiltedLaw_eq_div, tiltedPartition_eq_sum, hZ,
    sum_tiltedWeight_slab b K hg hh hm hN hx₀ hH, mul_div_mul_left _ _ hc]
  simp only [disorderedLawMean, disorderedSpinNormalized, div_mul_eq_mul_div, Finset.sum_div]

theorem tiltedLaw_slab_cov (b : Boundary) (K : ℝ) (hg : 0 < g) (hh : 0 < h)
    (hm : 0 < m) (hN : 0 < N) (hx₀ : SlabLegal P z x₀)
    (hH : ∀ s, r * A (slabRead S m N s) + t * D (slabRead S m N s) =
      d + ∑ i, H i * spin (s i)) (F G : MeshInterior S m N → ℝ) :
    disorderedLawCov (tiltedLaw (meshPinnedWeight b K g h P z) A D r t) F G =
    disorderedLawCov (disorderedSpinNormalized (slabPinWeight b K g h P z x₀ H))
      (fun s => F (slabRead S m N s)) (fun s => G (slabRead S m N s)) := by
  simp only [disorderedLawCov, tiltedLaw_slab_mean b K hg hh hm hN hx₀ hH]

end TFIMCKG
