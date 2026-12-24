module
public import TFIMCKG.ClassicalGapEntropyTransfer

/-! The classical critical intercept of the Gaussian CKG sampler: the only
external input is the square-lattice critical heat-bath spectral gap of
Lubetzky--Sly, Theorem 4.2, arXiv:1001.1613 (both free and periodic boundary;
independent rate-one site clocks).  The Poincaré-to-MLSI and the upgrade from
diagonal to arbitrary quantum inputs are proved in the present package. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators

theorem classical_card_bonds_le (L : ℕ) (b : Boundary) : (bonds L b).card ≤ 4*L^2 := by
  classical
  let F (x : Site L):=(bonds L b).filter (fun e => x∈e)
  have hsub : bonds L b⊆Finset.univ.biUnion F := by
    intro e he
    have hp : 0<e.card := by rw [card_bond he]; decide
    obtain ⟨x,hx⟩:=Finset.card_pos.mp hp
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨he,hx⟩⟩
  have h := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul Finset.univ F 4
    (fun x _ => card_tfim_bonds_at_site_le_four b x))
  simpa [card_site,pow_two,mul_comm] using h

private theorem classical_abs_bondSum_le (L : ℕ) (b : Boundary) (s : ClassicalConfiguration L) :
    |bondSum b s|≤4*(L:ℝ)^2 := by
  have he (e : Finset (Site L)) : |∏ x∈e,spin (s x)|=1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro x _
    cases hs:s x <;> norm_num [spin,hs]
  calc
    _ ≤ ∑ e∈bonds L b, |∏ x∈e,spin (s x)| := Finset.abs_sum_le_sum_abs _ _
    _ = ((bonds L b).card:ℝ) := by simp [he]
    _ ≤ _ := by exact_mod_cast classical_card_bonds_le L b

theorem classical_log_mass_volume_upper (L : ℕ) (b : Boundary) (K : ℝ)
    (s : ClassicalConfiguration L) :
    -Real.log (classicalGibbsProb b K s)≤(Real.log 2+8*|K|)*(L:ℝ)^2 := by
  let M := |K| * (4*(L:ℝ)^2)
  let E (z : ClassicalConfiguration L):=K*bondSum b z
  let Z:=∑ z,Real.exp (E z)
  have hE (z : ClassicalConfiguration L) : |E z|≤M := by
    rw [show |E z|= |K| * |bondSum b z| from abs_mul _ _]
    exact mul_le_mul_of_nonneg_left (classical_abs_bondSum_le L b z) (abs_nonneg K)
  have hπ : classicalGibbsProb b K s=Real.exp (E s)/Z := by
    have h:=orderedGibbsMass_classical_eq_spinWeight L b K s
    rwa [orderedGibbsMass,classical_gibbs_diag,Matrix.diagonal_apply_eq,Complex.ofReal_re] at h
  have hZ : 0<Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hc : Fintype.card (ClassicalConfiguration L)=2^(L^2) := by
    rw [show Fintype.card (ClassicalConfiguration L)=Fintype.card (Site L → Bool) from rfl,Fintype.card_fun,card_site]
    simp
  have hZu : Z≤(2:ℝ)^(L^2)*Real.exp M := by
    calc
      _ ≤ ∑ _z : ClassicalConfiguration L,Real.exp M := Finset.sum_le_sum fun z _ =>
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hE z))
      _ = _ := by simp [hc]
  have hlog:=Real.log_le_log hZ hZu
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at hlog
  rw [hπ,Real.log_div (Real.exp_pos _).ne' hZ.ne',Real.log_exp]
  have he := (abs_le.mp (hE s)).1
  dsimp only [M] at he hlog
  push_cast at hlog
  linarith

/-- Uniform of volume and boundary: a classical gap lower bound transfers to
the arbitrary-input quantum MLSI, losing only the number of spatial sites. -/
theorem tfim_zero_field_MLSI_of_heatBath_Poincare (K : ℝ) :
    ∃ c > (0:ℝ), ∀ (L : ℕ) (b : Boundary) (ℓ : ℝ), 0<L → 0≤ℓ →
    HasClassicalHeatBathPoincare (L:=L) b K ℓ →
    ∀ ρ : FaithfulDensityMatrix (ClassicalConfiguration L),
    let hQ:=hamiltonian_isHermitian L b K 0
    (c*ℓ/(L:ℝ)^2)*umegakiEntropy ρ (gibbsDensity _ hQ) ≤
      gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  obtain ⟨c,hc,_,_,hQ⟩:=tfim_zero_field_MLSI_rate_equivalence K
  let s:=Real.log 2+8*|K|
  have hs : 0≤s := add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  let A:=2*(5+4*s)
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨c/A,div_pos hc hA,?_⟩
  intro L b ℓ hL hℓ hP ρ
  have hl : 1≤(L:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hL)
  have hL2 : 1≤(L:ℝ)^2 := by nlinarith [sq_nonneg ((L:ℝ)-1)]
  let F:=2*(5+4*(s*(L:ℝ)^2))
  have hF : 0<F := by dsimp [F]; positivity
  have hmono : F≤A*(L:ℝ)^2 := by dsimp [F,A]; linarith
  have hHB : HasClassicalHeatBathMLSI (L:=L) b K (ℓ/F) :=
    classical_heatBath_Poincare_to_MLSI b K ℓ _ hℓ (by positivity) (classical_log_mass_volume_upper L b K) hP
  have h:= (hQ L b (ℓ/F) hL (div_nonneg hℓ hF.le)).1 hHB ρ
  have hfee : c/A*ℓ/(L:ℝ)^2≤c*(ℓ/F) := by
    calc
      _ = c*ℓ/(A*(L:ℝ)^2) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ c*ℓ/F := div_le_div_of_nonneg_left (mul_nonneg hc.le hℓ) hF hmono
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right hfee (umegakiEntropy_nonneg _ _)).trans h

/-- Taking the Lubetzky--Sly bound in its Poincaré form as an explicit
literature hypothesis, the physical quantum MLSI loses at most two powers of
side length. A natural-number exponent can always majorize the published
finite real exponent. Nothing here asserts the external critical gap as an
axiom or extends it to nonzero transverse field. -/
theorem tfim_zero_field_polynomial_MLSI_of_classical_critical_gap
    (K a : ℝ) (d N : ℕ) (ha : 0<a)
    (hLS : ∀ (L : ℕ) (b : Boundary), N≤L → 0<L →
      HasClassicalHeatBathPoincare (L:=L) b K (a/(L:ℝ)^d)) :
    ∃ C > (0:ℝ), ∀ (L : ℕ) (b : Boundary), N≤L → 0<L →
      ∀ ρ : FaithfulDensityMatrix (ClassicalConfiguration L),
      let hQ:=hamiltonian_isHermitian L b K 0
      (C/(L:ℝ)^(d+2))*umegakiEntropy ρ (gibbsDensity _ hQ) ≤
        gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  obtain ⟨c,hc,h⟩:=tfim_zero_field_MLSI_of_heatBath_Poincare K
  refine ⟨c*a,mul_pos hc ha,?_⟩
  intro L b hN hL ρ
  have H := h L b (a/(L:ℝ)^d) hL (by positivity) (hLS L b hN hL) ρ
  dsimp only at H ⊢
  rwa [pow_add,show c*a/((L:ℝ)^d*(L:ℝ)^2)=c*(a/(L:ℝ)^d)/(L:ℝ)^2 by simp only [div_eq_mul_inv,mul_inv_rev]; ring]


/-- The variational supremum in the project is admissible. This permits
passing in an actual optimal-gap lower bound, as quoted from the literature,
rather than assuming a separately normalized per-test bound. -/
theorem classicalHeatBathGap_poincare (L : ℕ) (b : Boundary) (K : ℝ) :
    HasClassicalHeatBathPoincare (L:=L) b K (classicalHeatBathGap L b K) := by
  have hE (f : ClassicalConfiguration L → ℝ) : 0≤classicalDirichlet (classicalGibbsProb b K) (classicalHBRate b K) f := by
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (mul_nonneg (classicalGibbsProb_pos b K s).le (classicalHeatBathFlipRate_pos _).le) (sq_nonneg _)
  have h0 : HasClassicalHeatBathPoincare (L:=L) b K 0 := fun f _ => by rw [zero_mul]; exact hE f
  intro f hf
  let V:=classicalCentredMoment b K f
  let E:=classicalDirichlet (classicalGibbsProb b K) (classicalHBRate b K) f
  have hv : 0≤V := Finset.sum_nonneg (fun s _ => mul_nonneg (classicalGibbsProb_pos b K s).le (sq_nonneg _))
  change classicalHeatBathGap L b K*V≤E
  rcases hv.eq_or_lt with h|h
  · rw [←h,mul_zero]; exact hE f
  · apply (le_div_iff₀ h).mp
    apply csSup_le ⟨0,h0⟩
    intro y hy
    exact (le_div_iff₀ h).mpr (hy f hf)

/-- The classical critical theorem of Lubetzky--Sly is the sole input in
this implication, as an inequality for the actual optimal heat-bath gap. -/
theorem tfim_zero_field_polynomial_MLSI_of_heatBathGap_lower
    (K a : ℝ) (d N : ℕ) (ha : 0<a)
    (hLS : ∀ (L : ℕ) (b : Boundary), N≤L → 0<L →
      a/(L:ℝ)^d ≤ classicalHeatBathGap L b K) :
    ∃ C > (0:ℝ), ∀ (L : ℕ) (b : Boundary), N≤L → 0<L →
      ∀ ρ : FaithfulDensityMatrix (ClassicalConfiguration L),
      let hQ:=hamiltonian_isHermitian L b K 0
      (C/(L:ℝ)^(d+2))*umegakiEntropy ρ (gibbsDensity _ hQ) ≤
        gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  apply tfim_zero_field_polynomial_MLSI_of_classical_critical_gap K a d N ha
  intro L b hN hL f hf
  have h:=classicalHeatBathGap_poincare L b K f hf
  exact (mul_le_mul_of_nonneg_right (hLS L b hN hL)
    (Finset.sum_nonneg (fun s _ => mul_nonneg (classicalGibbsProb_pos b K s).le (sq_nonneg (f s))))).trans h

end TFIMCKG

