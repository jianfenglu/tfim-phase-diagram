module
public import TFIMCKG.SpinInteriorTensor
public import TFIMCKG.SpinCutPropagation

/-! The boundary Duhamel estimate with any idle reference and a wholly
unbounded Hermitian tilt in the joint exterior algebra. The commutant
condition is only imposed against the embedded *interior* algebra. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Interval Kronecker
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def physicalIdleEmbedding : Matrix n n ℂ →⋆ₐ[ℂ] Matrix (n×m) (n×m) ℂ :=
  { spinLeftTensorAlgHom with
    map_star' := fun A => by
      change Aᴴ ⊗ₖ (1 : Matrix m m ℂ) = (A ⊗ₖ (1 : Matrix m m ℂ))ᴴ
      rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] }

theorem physicalIdleEmbedding_injective [Nonempty m] : Function.Injective (physicalIdleEmbedding (n:=n) (m:=m)) := by
  intro A B h;ext i j
  let x : m := Classical.choice inferInstance
  have hh := congrArg (fun P : Matrix (n×m) (n×m) ℂ=>P (i,x) (j,x)) h
  change A i j*(1 : Matrix m m ℂ) x x = B i j*(1 : Matrix m m ℂ) x x at hh
  simpa using hh

theorem physicalEmbedding_heisenbergTime (E : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ)
    (G A : Matrix n n ℂ) (t : ℝ) :
    E (heisenbergTime G A t) = heisenbergTime (E G) (E A) t := by
  have hE : Continuous E := E.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  simp only [heisenbergTime,map_mul,NormedSpace.map_exp E hE,map_smul]

theorem physicalEmbedding_hermitian (E : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : (E H).IsHermitian := by
  change star (E H)=E H
  rw [←map_star]
  exact congrArg E hH.eq

/-- The commutator with the arbitrary joint exterior tilt is exactly zero
for the cut evolution. The remaining boundary terms are solely those
of the unperturbed 2D physical Hamiltonian. -/
theorem tfim_tilted_realTimeCut_boundary {L : ℕ} (b : Boundary) (K g : ℝ) (S : Finset (Site L))
    (E : SpinCutMatrix (Site L) →⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E)
    (V : Matrix m m ℂ) (hV : V.IsHermitian)
    (hfar : ∀A∈spinCutAlgebra (S : Set (Site L)),Commute V (E A))
    (A : SpinCutMatrix (Site L)) (hA : A∈spinCutAlgebra (S : Set (Site L)))
    (t c : ℝ) (hc : ∀s∈uIcc 0 t, (∑ a∈spinCrossingBonds (bonds L b) S,
      lightConeComm (spinInteriorHamiltonian (bonds L b) S K g) (cutBondTerm K a) A s)≤c) :
    ‖heisenbergTime (E (hamiltonian L b K g)+V) (E A) t -
      E (heisenbergTime (spinInteriorHamiltonian (bonds L b) S K g) A t)‖ ≤ |t| *c := by
  let H := hamiltonian L b K g
  let G := spinInteriorHamiltonian (bonds L b) S K g
  let O := spinExteriorHamiltonian (bonds L b) S K g
  let B := spinCrossingBonds (bonds L b) S
  have hsplit : H-G=(∑e∈B,cutBondTerm K e)+O := hamiltonian_sub_spinInterior L b K g S
  have hd : Disjoint (↑Sᶜ : Set (Site L)) (↑S : Set (Site L)) := by
    rw [Finset.coe_compl];exact disjoint_compl_left_iff.mpr le_rfl
  rw [physicalEmbedding_heisenbergTime]
  apply norm_realTimeCut_sub_le_abs_mul _ _ _ ((physicalEmbedding_hermitian E (hamiltonian_isHermitian L b K g)).add hV)
  intro s hs
  let A' := heisenbergTime G A s
  have ha' : A'∈spinCutAlgebra (S : Set (Site L)) :=
    heisenbergTime_mem_spinCutAlgebra _ (spinInterior_mem (bonds L b) S K g) hA _
  have hv := (hfar A' ha').eq
  have hO := (commute_of_spinCutAlgebra_disjoint hd (spinExterior_mem (bonds L b) S K g) ha').eq
  rw [←physicalEmbedding_heisenbergTime]
  change ‖(E G-(E H+V))*E A'-E A'*(E G-(E H+V))‖≤c
  have cc : (E G-(E H+V))*E A'-E A'*(E G-(E H+V))=
      E ((G-H)*A'-A'*(G-H)) := by
    simp only [map_sub,map_mul]
    noncomm_ring [hv]
  rw [cc,NonUnitalStarAlgHom.norm_map E he,←neg_sub H G,neg_mul,mul_neg,neg_sub_neg,norm_sub_rev,hsplit,
    add_mul,mul_add,add_sub_add_comm,hO,sub_self,add_zero,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (hc s hs)

end TFIMCKG
