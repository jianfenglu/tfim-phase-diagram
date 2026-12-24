module
public import TFIMCKG.ExteriorCommonClockIterate
public import TFIMCKG.ExteriorTransportLocalTail

/-! Decay envelope for the actual iterates A_j in (6.6), not only the
commutator summands T_j. Both the prefix sum and the high-frequency tail
are uniformly bounded in the volume and in the cutoff index. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {L : ℕ}

theorem exterior_tilted_actual_iterate_exp_envelope (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (R₀ : ℕ) (hR₀ : 0<R₀)
    (X : SpinCutMatrix (Site L)) (hXH : X.IsHermitian)
    (hX : X∈spinCutAlgebra (spinLightConeBall b x R₀:Set (Site L))) (hXn : ‖X‖≤1)
    (F a k : ℝ) (hF : 0≤F) (ha : 0<a) (hk : exteriorThermalHeatRate K g≤k) :
    let r := exteriorDyadicRadius R₀
    let B j := spinLightConeBall b x (r j)
    let hQ := hamiltonian_isHermitian L b K g
    let Q := hamiltonian L b K g
    let e j := exteriorRegisterReindex (spinRegisterSplit (B j))
    let hQ' j := physicalEmbedding_hermitian (e j).toStarAlgHom hQ
    let t j := Real.exp (k*(1+(r j:ℝ))^4)
    let S := exteriorNormalizedGibbsSource hQ X
    let P j := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (B j)) (t j)
    (∀ j, exteriorTiltTestEnvelope ((e j) Q) (hQ' j) ((e j) X) (F*Real.exp (-a*(r j:ℝ)))) →
    let c := min a (1/4:ℝ)/2
    let C := Real.exp (c*(R₀:ℝ))+F/2+exteriorThermalSourcePrefactor/2+8
    0<c ∧ 0≤C ∧ ∀ j,‖purificationTransportIterate S P j‖≤C*Real.exp (-c*(r j:ℝ)) := by
  intro r B hQ Q e hQ' t S P hLPPL c C
  have hS : ‖S‖≤1 := (exterior_normalized_source_norm hQ X).trans hXn
  have hCtherm : 0≤exteriorThermalSourcePrefactor := by unfold exteriorThermalSourcePrefactor; positivity
  have hc : 0<c := by unfold c; exact half_pos (lt_min ha (by norm_num))
  have hC : 0≤C := by unfold C; positivity
  refine ⟨hc,hC,?_⟩
  have hIter := exterior_tfim_common_clock_iterate_bound L b K g x R₀ hR₀ X hXH hX hXn
    (fun j=>F*Real.exp (-a*(r j:ℝ))) (fun _=>by positivity) k hk hLPPL
  intro j
  cases j with
  | zero =>
    change ‖S‖≤C*Real.exp (-c*(r 0:ℝ))
    have h0 : r 0=R₀ := by simp [r,exteriorDyadicRadius]
    rw [h0]
    apply hS.trans
    have hh : Real.exp (c*(R₀:ℝ))≤C := by unfold C; linarith
    have he := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-c*(R₀:ℝ))).le
    rw [←Real.exp_add,show c*(R₀:ℝ)+(-c)*(R₀:ℝ)=0 by ring,Real.exp_zero] at he
    exact he
  | succ j =>
    let z := (r j:ℝ)
    have hz : 0≤z := by unfold z; positivity
    have hj : (j:ℝ)≤z := by unfold z; exact_mod_cast exterior_dyadic_radius_ge R₀ hR₀ j
    have hc₁ : 2*c≤a := by unfold c; linarith only [min_le_left a (1/4:ℝ)]
    have hc₂ : 2*c≤1/4 := by unfold c; linarith only [min_le_right a (1/4:ℝ)]
    have hcast : (r (j+1):ℝ)=2*z := by
      unfold z r exteriorDyadicRadius
      push_cast
      rw [pow_succ]
      ring
    have he₁ : Real.exp (-a*z)≤Real.exp (-(2*c)*z) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hc₁ hz])
    have he₂ : Real.exp (-z/2)≤Real.exp (-(2*c)*z) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hc₂ hz,hz])
    have he₃ : Real.exp (-z/4)≤Real.exp (-(2*c)*z) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hc₂ hz,hz])
    have hJexp : (j:ℝ)*Real.exp (-z/2)≤4*Real.exp (-z/4) := by
      have h₁ : (j:ℝ)≤4*Real.exp (z/4) := by
        linarith only [hj,Real.add_one_le_exp (z/4)]
      apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq
      rw [mul_assoc,←Real.exp_add]
      congr 2 <;> ring
    have hl : 2*‖S‖*((j:ℝ)*Real.exp (-z/2))≤8*Real.exp (-(2*c)*z) := by
      calc
        _ ≤ 2*(4*Real.exp (-z/4)) :=
          mul_le_mul (by linarith only [hS]) hJexp (by positivity) (by norm_num)
        _ ≤ 2*(4*Real.exp (-(2*c)*z)) := by gcongr
        _ = _ := by ring
    have h := hIter j
    change ‖purificationTransportIterate S P (j+1)‖≤
      (F*Real.exp (-a*z)+exteriorThermalSourcePrefactor*Real.exp (-z/2))/2+
        2*‖S‖*((j:ℝ)*Real.exp (-z/2)) at h
    rw [hcast]
    apply h.trans
    apply (add_le_add (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left he₁ hF) (mul_le_mul_of_nonneg_left he₂ hCtherm)) (by norm_num)) hl).trans
    unfold C
    have hpositive := mul_nonneg (Real.exp_pos (c*(R₀:ℝ))).le (Real.exp_pos (-(2*c)*z)).le
    have hExp : Real.exp (-c*(2*z))=Real.exp (-(2*c)*z) := by congr 1;ring
    rw [hExp]
    nlinarith only [hpositive]

theorem exterior_tilted_iterate_prefix_tail_budgets (R₀ : ℕ) (hR₀ : 0<R₀)
    (C c D : ℝ) (hC : 0≤C) (hc : 0<c) (hD : 1≤D) (ℓ : ℕ) :
    let u j := C*Real.exp (-c*(exteriorDyadicRadius R₀ j:ℝ))
    ∃ N : ℕ, (∀j<N,D*(1+(exteriorDyadicRadius R₀ j:ℝ))^4≤(ℓ:ℝ)) ∧
      Summable u ∧
      (∑ j∈Finset.range N,u j)≤C/(1-Real.exp (-c)) ∧
      (∑'j,u (j+N))≤
        (C*Real.exp c/(1-Real.exp (-c)))*
          Real.exp (-c*Real.sqrt (Real.sqrt ((ℓ:ℝ)/D))) := by
  intro u
  obtain ⟨N,_,hpre,_,hroot⟩ := exterior_quartic_prefix_index R₀ hR₀ D hD ℓ
  have hsum : Summable u := by
    unfold u
    exact (Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc)
      (fun j=>by exact_mod_cast exterior_dyadic_radius_ge R₀ hR₀ j)).mul_left C
  have hden : 0<1-Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  refine ⟨N,hpre,hsum,?_ ,?_⟩
  · apply (hsum.sum_le_tsum (Finset.range N) (fun _ _=>by unfold u; positivity)).trans
    unfold u
    rw [tsum_mul_left]
    have h := exterior_dyadic_exponential_tail R₀ hR₀ c hc 0
    simp only [zero_add] at h
    apply (mul_le_mul_of_nonneg_left h hC).trans
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _)))
  · unfold u
    rw [tsum_mul_left]
    have h := exterior_dyadic_exponential_tail R₀ hR₀ c hc N
    simp only [Nat.add_comm N] at h
    apply (mul_le_mul_of_nonneg_left h hC).trans
    let z := Real.sqrt (Real.sqrt ((ℓ:ℝ)/D))
    have he : Real.exp (-c*(exteriorDyadicRadius R₀ N:ℝ))≤
        Real.exp c*Real.exp (-c*z) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh : z≤1+(exteriorDyadicRadius R₀ N:ℝ) := hroot.le
      linarith only [mul_le_mul_of_nonneg_left hh hc.le]
    calc
      _ = (C/(1-Real.exp (-c)))*Real.exp (-c*(exteriorDyadicRadius R₀ N:ℝ)) := by ring
      _ ≤ (C/(1-Real.exp (-c)))*(Real.exp c*Real.exp (-c*z)) :=
        mul_le_mul_of_nonneg_left he (div_nonneg hC hden.le)
      _ = _ := by unfold z; ring

end TFIMCKG
