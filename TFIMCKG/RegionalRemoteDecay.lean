module
public import TFIMCKG.RegionalPhysicalCut
public import TFIMCKG.GaussianParentGram

/-! Uniform exterior-observable fixing by the uncut physical regional sampler.
The rate is exponential in buffer radius, with the natural area and elapsed-time
fees. No outside-unitary hypothesis or doubled-space norm bound is assumed. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix BigOperators Matrix.Norms.L2Operator CStarAlgebra ComplexOrder MatrixOrder

/-- A remote operator is almost fixed by all three proposals at a single
site under the original full Hamiltonian. -/
private theorem remoteSite {K g C θ : ℝ} (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ)
    (hr : 0 < r) (T : Set (Site L)) (hd : Disjoint T (spinLightConeBall b x r : Set (Site L)))
    (X : SpinCutMatrix (Site L)) (hX : X ∈ spinCutAlgebra T)
    (hcut :
      let p := fun a : Fin 3 => pauliProposals L (x,a)
      let H := hamiltonian_isHermitian L b K g
      let R := isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
      ‖(gaussianHeisenbergLinearMap H p).toContinuousLinearMap -
        (gaussianHeisenbergLinearMap R p).toContinuousLinearMap‖ ≤
        C*Real.exp (-θ*((r:ℝ)-1))) :
    ‖gaussianHeisenberg (hamiltonian_isHermitian L b K g)
      (fun a : Fin 3 => pauliProposals L (x,a)) X‖ ≤ C*Real.exp (-θ*((r:ℝ)-1))*‖X‖ := by
  let p := fun a : Fin 3 => pauliProposals L (x,a)
  let S := spinLightConeBall b x r
  let H := hamiltonian_isHermitian L b K g
  let R := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
  let M := (gaussianHeisenbergLinearMap H p).toContinuousLinearMap
  let N := (gaussianHeisenbergLinearMap R p).toContinuousLinearMap
  have hp a : (p a).IsHermitian := pauliProposals_isHermitian L _
  have hx : x ∈ S := mem_spinLightConeBall_center b x hr
  have hs (a : Fin 3) : p a ∈ spinCutAlgebra (S : Set (Site L)) := by
    fin_cases a
    · exact pauliX_mem_spinCutAlgebra hx
    · exact pauliY_mem_spinCutAlgebra hx
    · exact pauliZ_mem_spinCutAlgebra hx
  have hz := gaussianHeisenberg_zero_of_commute R p hp
    (commute_of_spinCutAlgebra_disjoint hd hX (spinInterior_mem (bonds L b) S K g))
    (fun a => commute_of_spinCutAlgebra_disjoint hd hX (hs a))
  have hact : (M-N) X = gaussianHeisenberg H p X := by
    change gaussianHeisenbergLinearMap H p X - gaussianHeisenbergLinearMap R p X = _
    rw [gaussianHeisenbergLinearMap_apply H p hp, gaussianHeisenbergLinearMap_apply R p hp, hz, sub_zero]
  change ‖gaussianHeisenberg H p X‖ ≤ _
  rw [← hact]
  exact ((M-N).le_opNorm X).trans (mul_le_mul_of_nonneg_right hcut (norm_nonneg X))

/-- Physical Appendix-A exterior fixing: the exact regional CP semigroup with
the full Hamiltonian changes any observable supported at distance at least
the cutoff radius from every proposal site by at most
t |B| C exp[-θ(r−1)] times its spectral norm. Covers both boundary choices
and includes all noncommutative inputs supported outside the buffered region. -/
theorem tfimRegional_remote_exp (K g : ℝ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ C ∧ ∀ (L : ℕ) (b : Boundary) (B : Finset (Site L))
    (r : ℕ), 0 < r → ∀ (T : Set (Site L)),
      (∀ x ∈ B, Disjoint T (spinLightConeBall b x r : Set (Site L))) →
    ∀ (X : SpinCutMatrix (Site L)), X ∈ spinCutAlgebra T → ∀ (t : ℝ) (ht : 0 ≤ t),
    ‖X - tfimRegionalSemigroupCP L b K g B t ht X‖ ≤
      t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))*‖X‖ := by
  obtain ⟨θ,C,hθ,hle,hC,h⟩ := tfimSitePhysical_generator_cut_exp K g
  refine ⟨θ,C,hθ,hle,hC,?_⟩
  intro L b B r hr T hd X hX t ht
  let p := fun a : B × Fin 3 => pauliProposals L (a.1.1,a.2)
  let H := hamiltonian_isHermitian L b K g
  let q (x : B) := fun a : Fin 3 => pauliProposals L (x.1,a)
  have hsum : gaussianHeisenberg H p X = ∑ x : B, gaussianHeisenberg H (q x) X := by
    rw [gaussianHeisenberg_eq_sum_proposals H p X, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => (gaussianHeisenberg_eq_sum_proposals H (q x) X).symm
  have hnorm : ‖gaussianHeisenberg H p X‖ ≤ (B.card:ℝ)*(C*Real.exp (-θ*((r:ℝ)-1))*‖X‖) := by
    rw [hsum]
    apply (norm_sum_le _ _).trans
    have hf (x : B) := remoteSite L b x.1 r hr T (hd x.1 x.2) X hX (h L b x.1 r hr)
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun x _ => hf x)
  exact (gaussianRegionalSemigroup_remote_action H p (fun _ => pauliProposals_isHermitian L _) t ht X).trans
    ((mul_le_mul_of_nonneg_left hnorm ht).trans_eq (by ring))

end TFIMCKG
