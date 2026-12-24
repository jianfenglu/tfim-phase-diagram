module
public import TFIMCKG.EntropyFlowMultiplicityBound

/-! Scale summation keeps the constants outside all volumes, boundaries,
source sets, couplings, and transport parameters. Its envelope input is an
ordinary family of separate H/C norm estimates, not a derivative estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 800000 in
theorem entropyFlow_abs_sum_of_uniform_pair_scales
    (Z₁ Z₂ : ℕ→ℝ) (hZ₁ : ∀j,0≤Z₁ j) (hZ₂ : ∀j,0≤Z₂ j)
    (hZ : Summable (fun j=>Z₁ j*Z₂ j)) :
    ∃ D : ℝ,0≤D ∧ ∀(L : ℕ) (b : Boundary) (K g U : ℝ) (W : TFIMExcitationFrame L),
    0≤U → RegionalTransportFrame b K g W U →
    ∀{q a : Type} [Fintype q] [Fintype a] (i : q→Site L) (m : ℕ),
    (∀y,(Finset.univ.filter (fun x : q=>i x=y)).card≤m) →
    ∀(A B : ℕ→q→a→SpinCutMatrix (Site L)) (Y : SpinCutMatrix (Site L))
      (δ : ℕ→q→a→ℝ) (c : ℝ),0≤c →
    (∀ j x t,regionalEntropyHSBound b (i x) K g 4 false (A j x) ((1+|t|)^4*Z₁ j) t) →
    (∀ j x t,regionalEntropyHSBound b (i x) K g 4 true (B j x) ((1+|t|)^4*Z₂ j) t) →
    let H := hamiltonian_isHermitian L b K g
    (∀ j x k,|δ j x k|≤c*entropyEndpointIntegral H (A j x k) Y*entropyEndpointIntegral H (B j x k) Y) →
    Summable (fun j=>∑x,∑k,|δ j x k|) ∧
      (∑'j,∑x,∑k,|δ j x k|)≤(m:ℝ)*c*D*(1+U)^2*excitationTransportedNumber W Y := by
  obtain ⟨B₀,hB₀,hCompare⟩ := entropyFlow_pair_abs_of_bounded_multiplicity
  let D := B₀*(∑'j,Z₁ j*Z₂ j)
  have hD : 0≤D := mul_nonneg hB₀ (tsum_nonneg fun j=>mul_nonneg (hZ₁ j) (hZ₂ j))
  refine ⟨D,hD,?_⟩
  intro L b K g U W hU hW q a _ _ i m hm A B Y δ c hc hA hB H hδ
  let N := excitationTransportedNumber W Y
  let J := (m:ℝ)*c*B₀*(1+U)^2*N
  have hN : 0≤N := Finset.sum_nonneg fun _ _=>by positivity
  have h (j : ℕ) : ∑x,∑k,|δ j x k|≤J*(Z₁ j*Z₂ j) := by
    refine (hCompare L b K g U W hU hW i m hm (A j) (B j) (Z₁ j) (Z₂ j)
      (hZ₁ j) (hZ₂ j) (hA j) (hB j) Y (δ j) c hc (hδ j)).trans_eq ?_
    dsimp only [J,N]
    ring
  have hb := hZ.mul_left J
  have hs := hb.of_nonneg_of_le (fun j=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _))) h
  refine ⟨hs,(hs.tsum_le_tsum h hb).trans_eq ?_⟩
  rw [tsum_mul_left]
  dsimp only [J,N,D]
  ring

theorem entropyFlow_reorder_signed_pair_bound
    {q a : Type*} [Fintype q] [Fintype a] (δ : ℕ→q→a→ℝ)
    (habs : Summable (fun j=>∑x,∑k,|δ j x k|)) :
    (∑x,∑'j,∑k,δ j x k)≤∑'j,∑x,∑k,|δ j x k| := by
  classical
  have h₀ (x : q) : Summable (fun j=>∑k,δ j x k) := by
    apply habs.of_norm_bounded
    intro j
    have hsum : |∑k,δ j x k|≤∑k,|δ j x k| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (δ j x)
    rw [Real.norm_eq_abs]
    exact hsum.trans (Finset.single_le_sum (f:=fun y : q=>∑k,|δ j y k|)
      (fun y _=>Finset.sum_nonneg fun _ _=>abs_nonneg _) (Finset.mem_univ x))
  have hsum : Summable (fun j=>∑x,∑k,δ j x k) := by
    apply habs.of_norm_bounded
    intro j
    apply (norm_sum_le Finset.univ (fun x=>∑k,δ j x k)).trans
    exact Finset.sum_le_sum (fun x _=> (norm_sum_le Finset.univ (δ j x)).trans_eq
      (Finset.sum_congr rfl (fun k _=>Real.norm_eq_abs (δ j x k))))
  rw [←Summable.tsum_finsetSum (fun x _=>h₀ x)]
  exact hsum.tsum_le_tsum
    (fun j=>Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun k _=>le_abs_self _))) habs

end TFIMCKG
