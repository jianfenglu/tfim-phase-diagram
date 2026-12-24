module
public import TFIMCKG.PhysicalEmbeddingState

/-! Natural compressed regional dynamics and its exact exterior algebra.
The idle reference is kept jointly with the cut and may be entangled. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {s m : Type*} [Fintype s] [DecidableEq s] [Fintype m] [DecidableEq m]

def regionalJointRegisterEquiv (D : Finset s) (m : Type*) :
    ((SpinConfig D×m)×SpinConfig (SpinOutside D))≃(SpinConfig s×m) where
  toFun a := ((spinRegisterSplit D).symm (a.1.1,a.2),a.1.2)
  invFun a := (((spinRegisterSplit D a.1).1,a.2),(spinRegisterSplit D a.1).2)
  left_inv := by rintro ⟨⟨i,v⟩,o⟩;simp
  right_inv := by rintro ⟨i,v⟩;simp

def regionalJointEmbedding (D : Finset s) :
    Matrix (SpinConfig D×m) (SpinConfig D×m) ℂ→⋆ₐ[ℂ] Matrix (SpinConfig s×m) (SpinConfig s×m) ℂ :=
  (regionalMatrixReindex (regionalJointRegisterEquiv D m)).toStarAlgHom.comp physicalIdleEmbedding

theorem regionalJointEmbedding_injective (D : Finset s) : Function.Injective (regionalJointEmbedding (m:=m) D) :=
  (regionalMatrixReindex (regionalJointRegisterEquiv D m)).injective.comp physicalIdleEmbedding_injective

theorem regionalJointEmbedding_idle (D : Finset s) (X : SpinCutMatrix D) :
    regionalJointEmbedding (m:=m) D (physicalIdleEmbedding X)=physicalIdleEmbedding (spinInteriorStarEmbedding D X) := by
  ext ⟨u,l⟩ ⟨v,t⟩
  change (X ((spinRegisterSplit D u).1) ((spinRegisterSplit D v).1) * (1: Matrix m m ℂ) l t) *
      (1: SpinCutMatrix (SpinOutside D)) ((spinRegisterSplit D u).2) ((spinRegisterSplit D v).2) =
    (X ((spinRegisterSplit D u).1) ((spinRegisterSplit D v).1) * (1: SpinCutMatrix (SpinOutside D)) ((spinRegisterSplit D u).2) ((spinRegisterSplit D v).2)) *
      (1: Matrix m m ℂ) l t
  ring

theorem spinInteriorStarEmbedding_hermitian_iff (D : Finset s) (X : SpinCutMatrix D) :
    (spinInteriorStarEmbedding D X).IsHermitian ↔ X.IsHermitian := by
  constructor
  · intro h;apply spinInteriorStarEmbedding_injective D
    change spinInteriorStarEmbedding D (star X)=_
    rw [map_star];exact h.eq
  · exact physicalEmbedding_hermitian _

theorem exists_regionalCompressedPauli {L : ℕ} (D : Finset (Site L)) (y : Site L) (hy : y∈D) (j : Fin 3) :
    ∃X : SpinCutMatrix D,spinInteriorStarEmbedding D X=pauliProposals L (y,j) := by
  have h : pauliProposals L (y,j)∈spinCutAlgebra (D : Set (Site L)) := by
    fin_cases j
    · exact pauliX_mem_spinCutAlgebra hy
    · exact pauliY_mem_spinCutAlgebra hy
    · exact pauliZ_mem_spinCutAlgebra hy
  rw [←spinEmbedInterior_range] at h
  exact h

def regionalCompressedPauli {L : ℕ} (D : Finset (Site L)) (y : Site L) (hy : y∈D) (j : Fin 3) : SpinCutMatrix D :=
  Classical.choose (exists_regionalCompressedPauli D y hy j)

theorem regionalCompressedPauli_embed {L : ℕ} (D : Finset (Site L)) (y : Site L) (hy : y∈D) (j : Fin 3) :
    spinInteriorStarEmbedding D (regionalCompressedPauli D y hy j)=pauliProposals L (y,j) :=
  Classical.choose_spec (exists_regionalCompressedPauli D y hy j)

theorem regionalCompressedPauli_hermitian {L : ℕ} (D : Finset (Site L)) (y : Site L) (hy : y∈D) (j : Fin 3) :
    (regionalCompressedPauli D y hy j).IsHermitian := by
  rw [←spinInteriorStarEmbedding_hermitian_iff,regionalCompressedPauli_embed]
  exact pauliProposals_isHermitian L _

/-- Every bond omitted by D is exterior to any ball with a one-layer
buffer in D, including the bonds which cross the edge of D. -/
theorem spinCut_difference_commutes_ball {L : ℕ} (b : Boundary) (K g : ℝ)
    (x : Site L) (r : ℕ) (D : Finset (Site L)) (hr : spinLightConeBall b x (r+1)⊆D)
    (A : SpinCutMatrix (Site L)) (hA : A∈spinCutAlgebra (spinLightConeBall b x r : Set (Site L))) :
    Commute (spinInteriorHamiltonian (bonds L b) D K g-hamiltonian L b K g) A := by
  let B := spinLightConeBall b x r
  have hBD : B⊆D := by
    intro y hy; apply hr;apply (mem_spinLightConeBall_iff_dist b x y _).mpr
    have h := (mem_spinLightConeBall_iff_dist b x y r).mp hy;omega
  have hh : Commute (hamiltonian L b K g-spinInteriorHamiltonian (bonds L b) D K g) A := by
    rw [hamiltonian_sub_spinInterior]
    apply Commute.add_left
    · apply Commute.sum_left
      intro e he
      have he₁ := Finset.mem_filter.mp he
      have he₂ := Finset.mem_filter.mp he₁.1
      have hd : Disjoint (e : Set (Site L)) (B : Set (Site L)) := by
        apply Set.disjoint_left.mpr
        intro y hy hyB
        apply he₂.2
        intro z hz
        let i : CutTermLabel L b := Sum.inr ⟨e,he₂.1⟩
        rcases cutTermSupport_pair_eq_or_adj i hy hz with h|h
        · exact hBD (h ▸ hyB)
        · apply hr;apply (mem_spinLightConeBall_iff_dist b x z _).mpr
          have h₁ := (mem_spinLightConeBall_iff_dist b x y r).mp hyB
          have h₂ := (tfimCutGraph_reachable b x y).dist_triangle_left z
          have h₃ := SimpleGraph.dist_eq_one_iff_adj.mpr h
          omega
      apply commute_of_spinCutAlgebra_disjoint hd _ hA
      exact (spinCutAlgebra _).smul_mem (spinCutBond_mem le_rfl) _
    · apply commute_of_spinCutAlgebra_disjoint _ (spinExterior_mem _ _ _ _) hA
      apply Set.disjoint_left.mpr
      intro y hy hyB
      exact (Finset.mem_compl.mp hy) (hBD hyB)
  simpa only [neg_sub] using hh.neg_left

end TFIMCKG
