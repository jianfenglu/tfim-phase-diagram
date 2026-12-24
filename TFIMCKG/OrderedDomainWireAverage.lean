module
public import TFIMCKG.OrderedDomainWireSlice

/-! A wire-uniform local estimate lifts to the unconditioned
ambient mesh law, and also to arbitrary positive exterior events.
This is the needed tower step for Eq. (8). -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {X V E G : Type*} [Fintype X] [Fintype V] [Fintype E] [Fintype G]

theorem ordered_domain_wire_exterior_bound
    (i : V → X) (s d : E → V) (sₑ dₑ : G → X) (J : E → ℝ) (K : G → ℝ)
    (hJ : ∀ e,0≤J e) (hK : ∀ e,0≤K e) (F : (E → Bool) → ℝ) (hF : ∀ a,0≤F a)
    (P : (G → Bool) → Prop) (δ : ℝ) :
    let S := Sum.elim (i∘s) sₑ
    let T := Sum.elim (i∘d) dₑ
    let Q := Sum.elim J K
    let W := fkBoundarySliceWeight S T Q
    0<(∑ b, if P b then finiteSlicePartition W b else 0) →
    (∀ b, P b → 0<fkBondWeight K b →
      let ext := fkClusterSetoid sₑ dₑ b
      let wire := fun _ : OrderedExteriorWirePair ext i => (1:ℝ)
      orderedFKWireSliceAverage (Sum.elim s (orderedExteriorWireSrc ext i))
        (Sum.elim d (orderedExteriorWireDst ext i)) (Sum.elim J wire) F ≤ δ) →
    finiteExteriorMean W (fun a => F a.1) P ≤ δ := by
  intro S T Q W hP hLoc
  have hNon (e : E ⊕ G) : 0≤Q e := by
    rcases e with e|e
    · exact hJ e
    · exact hK e
  have hw (a : (E → Bool) × (G → Bool)) : 0≤W a :=
    fkFreeBondMarginal_nonneg S T Q hNon _
  apply (finiteExteriorMean_mem_Icc W (fun a => F a.1) hw P 0 δ hP ?_).2
  intro b hb hbPos
  have hbBond : 0<fkBondWeight K b := by
    by_contra h
    have he : fkBondWeight K b=0 := le_antisymm (le_of_not_gt h) (fkBondWeight_nonneg _ hK _)
    have hz (a : E → Bool) : W (a,b)=0 := by
      have hZero := ordered_domain_wire_slice_weight i s d sₑ dₑ J K a b
      dsimp only at hZero
      simpa only [he,mul_zero,zero_div,zero_mul] using hZero
    have hh : finiteSlicePartition W b=0 := by simp [finiteSlicePartition,hz]
    exact hbPos.ne' hh
  refine ⟨?_,?_⟩
  · unfold finiteSliceMean
    exact div_nonneg (Finset.sum_nonneg (fun a _ => mul_nonneg (hw _) (hF _))) hbPos.le
  · exact (ordered_domain_wire_slice_law i s d sₑ dₑ J K b hbBond F).le.trans (hLoc b hb hbBond)

end TFIMCKG
