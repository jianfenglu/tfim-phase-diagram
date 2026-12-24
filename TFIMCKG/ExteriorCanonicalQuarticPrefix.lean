module
public import TFIMCKG.ExteriorTransportLocalTail

/-! The supported prefix chosen from the quartic clock is a function of the
radius and scalar parameters alone. In particular this same index works
at every point of a parameter path. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def exteriorQuarticCutIndex (R₀ : ℕ) (hR₀ : 0<R₀) (D : ℝ) (hD : 1≤D) (ℓ : ℕ) : ℕ :=
  Classical.choose (exterior_quartic_prefix_index R₀ hR₀ D hD ℓ)

theorem exterior_quartic_cut_index_spec (R₀ : ℕ) (hR₀ : 0<R₀) (D : ℝ) (hD : 1≤D) (ℓ : ℕ) :
    let N := exteriorQuarticCutIndex R₀ hR₀ D hD ℓ
    N≤ℓ+1 ∧
      (∀ j<N,D*(1+(exteriorDyadicRadius R₀ j:ℝ))^4≤(ℓ:ℝ)) ∧
      (ℓ:ℝ)<D*(1+(exteriorDyadicRadius R₀ N:ℝ))^4 ∧
      Real.sqrt (Real.sqrt ((ℓ:ℝ)/D))<1+(exteriorDyadicRadius R₀ N:ℝ) :=
  Classical.choose_spec (exterior_quartic_prefix_index R₀ hR₀ D hD ℓ)

theorem exterior_canonical_quartic_prefix_bound
    (S : Set ι) (R₀ : ℕ) (hR₀ : 0<R₀) (D : ℝ) (hD : 1≤D) (ℓ : ℕ)
    (T U : ℕ→(ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι))
    (C c δ : ℝ) (hC : 0≤C) (hc : 0<c) (hδ : 0≤δ)
    (hT : ∀j,‖T j‖≤C*Real.exp (-c*(exteriorDyadicRadius R₀ j:ℝ)))
    (hU : ∀j,D*(1+(exteriorDyadicRadius R₀ j:ℝ))^4≤(ℓ:ℝ) →
      exteriorDoubledLocalCLM S (U j) ∧ ‖T j-U j‖≤δ) :
    let V := ∑ j∈Finset.range (exteriorQuarticCutIndex R₀ hR₀ D hD ℓ), U j
    exteriorDoubledLocalCLM S V ∧
      ‖(∑' j,T j)-V‖≤((ℓ:ℝ)+1)*δ+
        C*Real.exp c*Real.exp (-c*Real.sqrt (Real.sqrt ((ℓ:ℝ)/D)))/(1-Real.exp (-c)) := by
  intro V
  let N := exteriorQuarticCutIndex R₀ hR₀ D hD ℓ
  obtain ⟨hN,hpre,_hpost,hroot⟩ := exterior_quartic_cut_index_spec R₀ hR₀ D hD ℓ
  have hGeom : Summable (fun j : ℕ=>Real.exp (-c*(exteriorDyadicRadius R₀ j:ℝ))) :=
    Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc)
      (fun j=>by exact_mod_cast exterior_dyadic_radius_ge R₀ hR₀ j)
  have hSummable : Summable (fun j=>‖T j‖) :=
    (hGeom.mul_left C).of_nonneg_of_le (fun _=>norm_nonneg _) hT
  obtain ⟨hLocal,hErr⟩ := exterior_local_supported_series_prefix N T U hSummable
    (fun j hj=>(hU j (hpre j hj)).1)
  refine ⟨hLocal,hErr.trans (add_le_add ?_ ?_)⟩
  · have h : (∑ j∈Finset.range N,‖T j-U j‖)≤(N:ℝ)*δ := by
      apply (Finset.sum_le_sum (fun j hj=>(hU j (hpre j (Finset.mem_range.mp hj))).2)).trans_eq
      simp [nsmul_eq_mul,N]
    apply h.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hδ
  · have hTshift : Summable (fun j=>‖T (j+N)‖) := (summable_nat_add_iff N).mpr hSummable
    have hGshift : Summable (fun j : ℕ=>Real.exp (-c*(exteriorDyadicRadius R₀ (j+N):ℝ))) :=
      (summable_nat_add_iff N).mpr hGeom
    apply (hTshift.tsum_le_tsum (fun j=>hT (j+N)) (hGshift.mul_left C)).trans
    rw [tsum_mul_left]
    have hTail := exterior_dyadic_exponential_tail R₀ hR₀ c hc N
    simp only [Nat.add_comm N] at hTail
    apply (mul_le_mul_of_nonneg_left hTail hC).trans
    have hd : 0≤1-Real.exp (-c) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hroot.le)]

/-- Same-collar transport using the original full Gibbs center and a
time-independent number of scales. -/
def exteriorPhysicalQuarticCutApprox (L : ℕ) (b : Boundary)
    (K g k : ℝ) (i : Site L) (R₀ : ℕ) (hR₀ : 0<R₀) (D : ℝ) (hD : 1≤D)
    (ℓ : ℕ) (X : SpinCutMatrix (Site L)) : ExteriorSpinHilbert (Site L)→L[ℂ]ExteriorSpinHilbert (Site L) :=
  let r := exteriorDyadicRadius R₀
  let B j := spinLightConeBall b i (r j)
  let Z := spinLightConeBall b i ℓ
  let Q := hamiltonian L b K g
  let Qc := spinInteriorHamiltonian (bonds L b) Z K g
  let hQ := hamiltonian_isHermitian L b K g
  let hQc := isHermitian_spinInteriorHamiltonian (bonds L b) Z K g
  let t j := Real.exp (k*(1+(r j:ℝ))^4)
  let Sc := exteriorApproxGibbsSource Qc X (((gibbsDensity Q hQ).matrix*X).trace.re)
  let Pc (j m : ℕ) := exteriorDoubledHeatEuclidean hQc
    (exteriorTFIMRegionalProposal L (B (min m j))) (t (min m j))
  ∑ j∈Finset.range (exteriorQuarticCutIndex R₀ hR₀ D hD ℓ), purificationTransportTerm Sc (Pc j) j

end TFIMCKG
