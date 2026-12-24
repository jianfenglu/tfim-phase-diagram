module
public import TFIMCKG.ExteriorLRPairedTwirl
public import TFIMCKG.ExteriorLRSpinMetric

/-! Consume the previously obtained time-ordered exterior commutator
estimate. The same literal Pauli-word twirl turns its kernel tail into
a supported doubled-neighborhood approximant. This does not reprove
Duhamel or assume the fast MLSI. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Matrix.Norms.L2Operator

def exteriorLRSpinNeighborhood {L : ℕ} (b : Boundary) (X : Finset (Site L)) (l : ℕ) :
    Finset (Site L) :=
  X.biUnion (fun u=>spinLightConeBall b u l)

theorem exterior_lr_spin_weight_tail {L : ℕ} (b : Boundary)
    (X : Finset (Site L)) (l : ℕ) (a P : ℝ) (ha : 0≤a) (hP : 0≤P)
    (hMass : ∀u : Site L,(∑ v : Site L,exteriorLRPoly ((tfimCutGraph L b).dist u v:ℝ))≤P) :
    (∑ u∈X,∑ v∈(exteriorLRSpinNeighborhood b X l)ᶜ,
      exteriorLRWeight a ((tfimCutGraph L b).dist u v:ℝ))≤
      (X.card:ℝ)*P*Real.exp (-a*Real.sqrt (Real.sqrt (l:ℝ))) := by
  classical
  let E := (exteriorLRSpinNeighborhood b X l)ᶜ
  let Q := Real.exp (-a*Real.sqrt (Real.sqrt (l:ℝ)))
  have hQ : 0≤Q := (Real.exp_pos _).le
  have h (u : Site L) (hu : u∈X) : (∑ v∈E,exteriorLRWeight a ((tfimCutGraph L b).dist u v:ℝ))≤P*Q := by
    have hv (v : Site L) (hv : v∈E) : l≤(tfimCutGraph L b).dist u v := by
      by_contra! h'
      have hb := (mem_spinLightConeBall_iff_dist b u v l).mpr h'
      exact (Finset.mem_compl.mp hv) (Finset.mem_biUnion.mpr ⟨u,hu,hb⟩)
    calc
      _ ≤ ∑ v∈E,Q*exteriorLRPoly ((tfimCutGraph L b).dist u v:ℝ) := by
        apply Finset.sum_le_sum
        intro v hv'
        unfold exteriorLRWeight
        apply mul_le_mul_of_nonneg_right _ (exterior_lr_poly_nonneg _ (Nat.cast_nonneg _))
        unfold Q
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha)
        exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast hv v hv'))
      _ = Q*(∑ v∈E,exteriorLRPoly ((tfimCutGraph L b).dist u v:ℝ)) := by rw [Finset.mul_sum]
      _ ≤ Q*P := by
        apply mul_le_mul_of_nonneg_left _ hQ
        apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) _).trans (hMass u)
        exact fun _ _ _=>exterior_lr_poly_nonneg _ (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _
  change (∑ u∈X,∑ v∈E,exteriorLRWeight a ((tfimCutGraph L b).dist u v:ℝ))≤(X.card:ℝ)*P*Q
  calc
    _ ≤ ∑ _u∈X,P*Q := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

/-- Final inference from the finite-kernel commutator estimate. Applying
this to either Heisenberg orientation gives the same supported error.
The support predicate is the literal doubled support of the dynamics. -/
theorem exterior_lr_spin_conjugation_ball_approx {L : ℕ} (b : Boundary)
    (X : Finset (Site L)) (l : ℕ) (a P C : ℝ) (ha : 0≤a) (hP : 0≤P) (hC : 0≤C)
    (D : ExteriorSpinHilbert (Site L)→L[ℂ]ExteriorSpinHilbert (Site L))
    (hMass : ∀u : Site L,(∑ v : Site L,exteriorLRPoly ((tfimCutGraph L b).dist u v:ℝ))≤P) :
    let S := exteriorLRSpinNeighborhood b X l
    (∀V : ExteriorSpinHilbert (Site L)→L[ℂ]ExteriorSpinHilbert (Site L),
      exteriorDoubledLocalCLM ((S:Set (Site L))ᶜ) V→‖V‖≤1→
      ‖D*V-V*D‖≤C*(∑ u∈X,∑ v∈Sᶜ,exteriorLRWeight a ((tfimCutGraph L b).dist u v:ℝ))) →
    exteriorDoubledLocalCLM (S:Set (Site L)) (exteriorLRPairedTwirl S D) ∧
    ‖D-exteriorLRPairedTwirl S D‖≤
      C*((X.card:ℝ)*P*Real.exp (-a*Real.sqrt (Real.sqrt (l:ℝ)))) := by
  intro S hComm
  refine ⟨exterior_lr_paired_twirl_supported S D,?_⟩
  apply (exterior_lr_paired_twirl_error S D _ hComm).trans
  exact mul_le_mul_of_nonneg_left (exterior_lr_spin_weight_tail b X l a P ha hP hMass) hC

end TFIMCKG
