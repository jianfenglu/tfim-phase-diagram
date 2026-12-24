module

public import TFIMCKG.NewResults.Erasure.Config
public import TFIMCKG.NewResults.Erasure.Cost
public import TFIMCKG.NewResults.Erasure.Bond
public import TFIMCKG.RegionalCutDimensions
import TFIMCKG.ExteriorJointClock

/-! Cut Hamiltonians and changes of weight in the original spin register,
Appendix L.2.3, L5792–5799. -/

public section
namespace TFIMCKG
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker
  ContinuousFunctionalCalculus

variable {L : ℕ}

/-- The Hamiltonian obtained by deleting just the crossing bonds splits
on exactly the register used in the prefix trace. -/
theorem erasure_cut_split (b : Boundary) (K g : ℝ) (S : Finset (Site L)) :
    let J := ∑ e ∈ spinCrossingBonds (bonds L b) S, cutBondTerm K e
    let P := regionalCompressedHamiltonian b K g S
    ∃ C : SpinCutMatrix (SpinOutside S), C.IsHermitian ∧
      exteriorRegisterReindex (spinRegisterSplit S) (hamiltonian L b K g - J) =
        (P ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) + ((1 : SpinCutMatrix S) ⊗ₖ C) := by
  intro J P
  let e := spinRegisterSplit S
  have hc := spinExterior_mem (bonds L b) S K g
  rw [Finset.coe_compl, ← spinEmbedExterior_range] at hc
  obtain ⟨C,hC⟩ := hc
  have hi : exteriorRegisterReindex e.symm (P ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))) =
      spinInteriorHamiltonian (bonds L b) S K g :=
    regionalCompressedHamiltonian_embed b K g S
  have ho : exteriorRegisterReindex e.symm ((1 : SpinCutMatrix S) ⊗ₖ C) =
      spinExteriorHamiltonian (bonds L b) S K g := hC
  have he : hamiltonian L b K g - J =
      spinInteriorHamiltonian (bonds L b) S K g + spinExteriorHamiltonian (bonds L b) S K g := by
    have h := hamiltonian_sub_spinInterior L b K g S
    change _ - _ = J + _ at h
    rw [sub_eq_iff_eq_add.mp h]
    abel
  refine ⟨C, ?_, ?_⟩
  · have hH := hamiltonian_sub_cutBonds_isHermitian b K g (spinCrossingBonds (bonds L b) S)
    have hx := hH.sub (isHermitian_spinInteriorHamiltonian (bonds L b) S K g)
    rw [he, add_sub_cancel_left, ← ho] at hx
    have hh : ((1 : SpinCutMatrix S) ⊗ₖ C).IsHermitian := by
      apply (exteriorRegisterReindex e.symm).injective
      exact (map_star (exteriorRegisterReindex e.symm) _).trans hx.eq
    let u : SpinConfig S := fun _ => false
    ext i j : 1
    simpa using hh.apply (u,i) (u,j)
  · rw [he, ← hi, ← ho, ← map_add]
    exact (exteriorRegisterReindex e).apply_symm_apply _

/-- Transfer the product estimate back to spin coordinates. The two
opposite orderings of the factors are related by a permutation. -/
theorem schattenEven_spinPrefix_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 0 < m) (S : Finset ι)
    (σ ν : FaithfulDensityMatrix (SpinConfig ι))
    (νP : FaithfulDensityMatrix (SpinConfig S))
    (νC : FaithfulDensityMatrix (SpinConfig (SpinOutside S)))
    (he : ∀ t : ℝ, exteriorRegisterReindex (spinRegisterSplit S) (ν.matrix ^ t) =
      (νP.matrix ^ t) ⊗ₖ (νC.matrix ^ t)) (F : SpinCutMatrix ι) :
    let s := (2 * (m : ℝ))⁻¹
    schattenEven m (spinPrefix S σ.matrix F * ν.matrix ^ s) ≤
      schattenEven m (F * ν.matrix ^ s) * ‖ν.matrix ^ (-s) * σ.matrix ^ s‖ := by
  intro s
  let e := spinRegisterSplit S
  let r := e.trans (Equiv.prodComm _ _)
  let R := exteriorRegisterReindex r (σ.matrix ^ s)
  have hr : exteriorRegisterReindex r (ν.matrix ^ (-s)) =
      (νC.matrix ^ (-s)) ⊗ₖ (νP.matrix ^ (-s)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change exteriorRegisterReindex e (ν.matrix ^ (-s)) (j,i) (l,k) = _
    rw [he, Matrix.kronecker_apply, Matrix.kronecker_apply, mul_comm]
  obtain ⟨hT, hσ, hn, _⟩ := schattenEven_faithful_root hm σ
  have hR : R.IsHermitian :=
    (map_star (exteriorRegisterReindex r) _).symm.trans
      (congrArg (exteriorRegisterReindex r) hT.eq)
  have h1 : schattenEven m R = 1 := (schattenEven_reindex r _ m).trans hn
  have hp : R^(2*m) = exteriorRegisterReindex r σ.matrix :=
    (map_pow (exteriorRegisterReindex r) _ _).symm.trans (congrArg (exteriorRegisterReindex r) hσ)
  obtain ⟨_, _, hA, hW⟩ := schattenEven_faithful_root hm νP
  obtain ⟨_, _, hB, hV⟩ := schattenEven_faithful_root hm νC
  have h := schattenEven_prefixProjection_product hm R hR h1 _ _ hB hV _ _ hA hW
    (νC.matrix ^ s) (exteriorRegisterReindex e F)
  have hs := spinPrefix_split S σ.matrix F
  dsimp only at hs
  rw [← schattenEven_reindex e _ m, ← schattenEven_reindex e (F * _) m, map_mul, map_mul,
    he, hs, ← exteriorRegisterReindex_norm r, map_mul, hr]
  rw [hp] at h
  exact h

end TFIMCKG
