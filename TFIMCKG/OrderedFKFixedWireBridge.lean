module
public import TFIMCKG.OrderedDomainWireUniformBound

/-! A positive actual exterior slice is exactly one finite wired
inner law. This small fixed-slice bridge avoids elaborating an
entire translated-torus expectation and a wire quotient together. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

universe u
variable {X V E G : Type u} [Fintype X] [Fintype V] [Fintype E] [Fintype G]

theorem orderedFKFixedOutside_upper
    (i : V→X) (s d : E→V) (S D : G→X) (J : E→ℝ) (K : G→ℝ) (hK : ∀ e,0≤K e)
    (b : G→Bool) (F : (E→Bool)→ℝ) (δ : ℝ)
    (hUniform : OrderedUniformWireUpper s d J F δ) :
    let W := orderedExteriorDomainWeight i s d S D J K
    0<finiteSlicePartition W b → finiteSliceMean W (fun a=>F a.1) b≤δ := by
  intro W hPos
  have hBond : 0<fkBondWeight K b := by
    by_contra h
    have h0 := le_antisymm (le_of_not_gt h) (fkBondWeight_nonneg K hK b)
    have hZero (a : E→Bool) : W (a,b)=0 := by
      have hWeight := ordered_domain_wire_slice_weight i s d S D J K a b
      dsimp only at hWeight
      unfold W orderedExteriorDomainWeight
      simpa only [h0,mul_zero,zero_div,zero_mul] using hWeight
    have hSum : finiteSlicePartition W b=0 := by simp [finiteSlicePartition,hZero]
    exact hPos.ne' hSum
  have hLaw := ordered_domain_wire_slice_law i s d S D J K b hBond F
  dsimp only at hLaw
  unfold W orderedExteriorDomainWeight
  rw [hLaw]
  let ext := fkClusterSetoid S D b
  exact hUniform (OrderedExteriorWirePair ext i) (orderedExteriorWireSrc ext i)
    (orderedExteriorWireDst ext i) (fun _=>1) (fun _=>by norm_num)

end TFIMCKG
