module
public import TFIMCKG.ExteriorJointClock
public import TFIMCKG.ExteriorVariationalFlow

/-! Physical area bounds and exact exterior summand at a finite region.
The double commutator has at most quadratic growth in the region size,
which is sufficient for the same-exterior variational estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker BigOperators

def exteriorCutTerms {L : ℕ} (b : Boundary) (B : Finset (Site L)) : Finset (CutTermLabel L b) :=
  Finset.univ.filter (fun j=>¬Disjoint (cutTermSupport j) B)

def exteriorTouchedHamiltonian (L : ℕ) (b : Boundary) (B : Finset (Site L)) (K g : ℝ) :
    SpinCutMatrix (Site L) :=
  ∑ j ∈ exteriorCutTerms b B,cutTermMatrix K g j

theorem exterior_touched_hamiltonian_norm (L : ℕ) (b : Boundary) (B : Finset (Site L)) (K g : ℝ) :
    ‖exteriorTouchedHamiltonian L b B K g‖≤5*max |K| |g| *(B.card:ℝ) := by
  unfold exteriorTouchedHamiltonian
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ exteriorCutTerms b B,max |K| |g| :=
      Finset.sum_le_sum fun j _=>cutTerm_norm_le K g j
    _ = ((exteriorCutTerms b B).card:ℝ)*max |K| |g| := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hcard : ((exteriorCutTerms b B).card:ℝ)≤5*(B.card:ℝ) := by
        exact_mod_cast tfim_incident_region_card b B
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

theorem exterior_hamiltonian_tensor_split (L : ℕ) (b : Boundary) (B : Finset (Site L)) (K g : ℝ) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L b K g)
    let H := exteriorRegisterReindex e (exteriorTouchedHamiltonian L b B K g)
    ∃ V : SpinCutMatrix (SpinOutside B), Q=H+(1:SpinCutMatrix B)⊗ₖV := by
  classical
  intro e Q H
  let J := cutTermMatrix (L:=L) (b:=b) K g
  let D := exteriorCutTerms b B
  have hsum : (∑j,J j)=hamiltonian L b K g := by
    rw [hamiltonian_eq_spinCut_sum,Fintype.sum_sum_type]
    dsimp only [J,cutTermMatrix]
    rw [add_comm]
    congr 1
    exact Finset.sum_attach _ _
  have hRest : (∑ j∈Dᶜ,J j) ∈ spinCutAlgebra ((B:Set _)ᶜ) := by
    apply Subalgebra.sum_mem
    intro j hj
    have hD : Disjoint (cutTermSupport j) B := by
      simpa [D,exteriorCutTerms] using hj
    apply exterior_spinCut_mono _ (cutTerm_mem_support K g j)
    intro x hx
    exact fun hxB => Finset.disjoint_left.mp hD hx hxB
  rw [←spinEmbedExterior_range] at hRest
  obtain ⟨V,hV⟩ := hRest
  refine ⟨V,?_⟩
  change spinEmbedExterior B V = (∑ j∈Dᶜ,J j) at hV
  have hsplit : hamiltonian L b K g = exteriorTouchedHamiltonian L b B K g + spinEmbedExterior B V := by
    rw [hV,←hsum]
    exact (Finset.sum_add_sum_compl D J).symm
  have he : exteriorRegisterReindex e (spinEmbedExterior B V) = (1:SpinCutMatrix B)⊗ₖV := by
    ext i j
    rw [exteriorRegisterReindex_apply,spinEmbedExterior_entries]
    change ((1:SpinCutMatrix B)⊗ₖV) (e (e.symm i)) (e (e.symm j))=_
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change exteriorRegisterReindex e (hamiltonian L b K g) = _
  rw [hsplit,map_add,he]

set_option maxHeartbeats 1200000 in
theorem exterior_joint_double_ad (L : ℕ) (b : Boundary) (B : Finset (Site L)) (K g : ℝ)
    (X : SpinCutMatrix B) (hX : ‖X‖≤1) :
    let Q := exteriorRegisterReindex (spinRegisterSplit B) (hamiltonian L b K g)
    let A := physicalIdleEmbedding (m:=SpinConfig (SpinOutside B)) X
    ‖Q*(Q*A-A*Q)-(Q*A-A*Q)*Q‖≤(10*max |K| |g|)^2*(B.card:ℝ)*((B.card:ℝ)+1) := by
  intro Q A
  let e := spinRegisterSplit B
  let Q₀ := hamiltonian L b K g
  let X₀ := spinEmbedInterior B X
  have hXn : ‖X₀‖≤1 := by
    rw [←exteriorRegisterReindex_norm e X₀,exterior_reindex_idle B,
      NonUnitalStarAlgHom.norm_map (physicalIdleEmbedding (n:=SpinConfig B) (m:=SpinConfig (SpinOutside B)))
        physicalIdleEmbedding_injective]
    exact hX
  have H := exterior_tfim_ad_growth L b K g 2 B X₀ (spinEmbedInterior_mem B X)
  simp only [pow_succ,pow_zero,one_mul,Module.End.mul_apply,exteriorAd_apply] at H
  have hP : ((B.card.ascFactorial 2:ℕ):ℝ)=(B.card:ℝ)*((B.card:ℝ)+1) := by
    simp only [Nat.ascFactorial_succ,Nat.ascFactorial_zero,Nat.mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  change ‖Q₀*(Q₀*X₀-X₀*Q₀)-(Q₀*X₀-X₀*Q₀)*Q₀‖≤_ at H
  rw [←exteriorRegisterReindex_norm e (Q₀*(Q₀*X₀-X₀*Q₀)-(Q₀*X₀-X₀*Q₀)*Q₀)]
    at H
  simp only [map_mul,map_sub] at H
  rw [show exteriorRegisterReindex e X₀=A from exterior_reindex_idle B X] at H
  have hD := H.trans (mul_le_of_le_one_right (by positivity) hXn)
  simpa [hP,pow_two,mul_assoc, Q, Q₀, A, e, X₀] using hD

end TFIMCKG
