module

public import TFIMCKG.NewResults.Bootstrap.Squaring
public import TFIMCKG.NewResults.Bootstrap.Quarter

/-!
# Critical winding on sufficiently fine time meshes

Appendix I.4 and I.5.3, L4643–4661 and L4708–4712. A seed at
even sizes suffices, since every starting size becomes even
after one doubling. The mesh threshold may depend on the starting
size and the strict lower target. All doublings use a common mesh.
-/

public section
namespace TFIMCKG
open Filter

private theorem small_mass_seed {r : ℕ} {d c u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 4*d) (hd : d ≤ 1/6)
    (hc : c ≤ (r:ℝ)^2 * (4*u*(1+u))) : c/32 ≤ (r:ℝ)^2*d := by
  have he : 4*u*(1+u) ≤ 32*d := calc
    _ ≤ 4*u*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by linarith
  linarith only [hc,mul_le_mul_of_nonneg_left he (sq_nonneg (r:ℝ))]

theorem critical_even_seed (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∀ᶠ M in atTop,
      c ≤ (r:ℝ)^2 * squareWinding K g M (r+r) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨c,hc,h⟩ := critical_quarter_mass g hg
  refine ⟨min (1/6) (c/32),by positivity,fun r hr => ?_⟩
  filter_upwards [h r hr] with M hM
  by_cases hd : squareWinding K g M (r+r) ≤ 1/6
  · rw [show 4*r = (r+r)+(r+r) by omega] at hM
    obtain ⟨S⟩ := exists_cylinderSpectrum hK g K ((r+r)+(r+r)) M
    exact (min_le_right _ _).trans (small_mass_seed (S.mass_nonneg (r+r))
      (S.mass_rotated hK hg (by omega) hd) hd (hM S))
  · have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    exact (min_le_left _ _).trans ((le_of_not_ge hd).trans
      (le_mul_of_one_le_left (squareWinding_nonneg hK hg _ _) (one_le_pow₀ hr')))

private theorem seed_excludes_small {K g c δ : ℝ} {n M j : ℕ}
    (hK : 0 ≤ K) (hg : 0 < g) (hn : 1 ≤ n) (hδ : δ < 1/32)
    (he : (n:ℝ)^2 * (((2^j : ℕ):ℝ)^2 * (32*δ)^(2^j)) < c)
    (hs : c ≤ ((n*2^j : ℕ):ℝ)^2 * squareWinding K g M (n*2^j+n*2^j)) :
    δ < squareWinding K g M n := by
  by_contra! h
  have hn' : 0 ≤ 32 * squareWinding K g M n :=
    mul_nonneg (by norm_num) (squareWinding_nonneg hK hg _ _)
  have hu : 32 * δ ≤ 1 := by linarith
  have hq : 32 * squareWinding K g M n ≤ 32*δ := by linarith only [h]
  have hp := (squareWinding_dyadic hK hg M hn (hq.trans hu) (j+1)).trans
    (pow_le_pow_left₀ hn' hq _)
  rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two] at hp
  have ht := pow_le_pow_of_le_one (hn'.trans hq) hu (show 2^j ≤ 2^j*2 by omega)
  have hm : squareWinding K g M (n*2^j+n*2^j) ≤ (32*δ)^(2^j) := by
    linarith only [hp,ht,squareWinding_nonneg hK hg M (n*2^j+n*2^j)]
  have hh := hs.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  rw [Nat.cast_mul,mul_pow,mul_assoc] at hh
  exact he.not_ge hh

/-- A common strictly sub-threshold target is eventually exceeded
at every fixed size, before taking the time limit. -/
theorem critical_squareWinding (g : ℝ) (hg : 0 < g) {n : ℕ} (hn : 2 ≤ n)
    {δ : ℝ} (hδ : δ < 1/32) :
    ∀ᶠ M in atTop, δ < squareWinding (tfimThermalCriticalCoupling g) g M n := by
  have hK := (tfim_thermalCriticalCoupling_pos hg.le).le
  rcases lt_or_ge δ 0 with hd | hd
  · exact Eventually.of_forall fun M => hd.trans_le (squareWinding_nonneg hK hg M n)
  obtain ⟨c,hc,h⟩ := critical_even_seed g hg
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by positivity : 0 ≤ 32 * δ) (by linarith only [hδ])).const_mul ((n:ℝ)^2)
  rw [mul_zero] at ht
  obtain ⟨j,hj⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hc))
  have hn' : 2 ≤ n*2^j := hn.trans (Nat.le_mul_of_pos_right _ (by positivity))
  filter_upwards [h (n*2^j) hn'] with M hM
  exact seed_excludes_small hK hg (by omega) hδ (hj _ j.lt_two_pow_self.le) hM

end TFIMCKG
