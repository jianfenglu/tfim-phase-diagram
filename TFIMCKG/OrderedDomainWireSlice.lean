module
public import TFIMCKG.OrderedDomainWireGraph
public import TFIMCKG.OrderedAnnulusWireSliceNormalize

/-! Exact fixed-exterior conditional FK law, evaluated on the same
local intrinsic observable. Exterior-only components and frozen
bond products cancel; no monotonicity of two-arm failure is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {X V E G : Type*} [Fintype X] [Fintype V] [Fintype E] [Fintype G]

def orderedExteriorCondFactor (S : Setoid X) (i : V → X) : ℝ :=
  (2:ℝ)^Nat.card (Quotient S) /
    (2:ℝ)^Nat.card (Quotient (orderedAnchorBefore (fun u v => decide (S.r (i u) (i v)))))

private theorem ordered_domain_wire_allOpen_factor_pos (S : Setoid X) (i : V → X) :
    0 < fkBondWeight (fun _ : OrderedExteriorWirePair S i => (1:ℝ)) (fun _ => true) := by
  unfold fkBondWeight
  apply Finset.prod_pos
  intro e _
  change 0 < 1-Real.exp (-2*1)
  rw [sub_pos,Real.exp_lt_one_iff]
  norm_num

theorem ordered_domain_wire_slice_weight
    (i : V → X) (s d : E → V) (sₑ dₑ : G → X) (J : E → ℝ) (K : G → ℝ)
    (a : E → Bool) (b : G → Bool) :
    let S := fkClusterSetoid sₑ dₑ b
    let W := OrderedExteriorWirePair S i
    let L := fun _ : W => (1:ℝ)
    let C := (orderedExteriorCondFactor S i * fkBondWeight K b) / fkBondWeight L (fun _ => true)
    fkBoundarySliceWeight (Sum.elim (i∘s) sₑ) (Sum.elim (i∘d) dₑ) (Sum.elim J K) (a,b) =
      C * fkBoundarySliceWeight (Sum.elim s (orderedExteriorWireSrc S i))
        (Sum.elim d (orderedExteriorWireDst S i)) (Sum.elim J L) (a,fun _ => true) := by
  intro S W L C
  have h := ordered_domain_wire_cluster_factor S i s d a
  dsimp only at h
  rw [ordered_domain_wire_after_eq S i s d a] at h
  have hAmbient := ordered_domain_ambient_wire_eq i s d sₑ dₑ a b
  have hP (x : G → Bool) :
      fkBondWeight (Sum.elim J K) (Sum.elim a x)=fkBondWeight J a*fkBondWeight K x := by
    unfold fkBondWeight
    rw [Fintype.prod_sum_type]
    rfl
  have hQ (x : W → Bool) :
      fkBondWeight (Sum.elim J L) (Sum.elim a x)=fkBondWeight J a*fkBondWeight L x := by
    unfold fkBondWeight
    rw [Fintype.prod_sum_type]
    rfl
  unfold fkBoundarySliceWeight fkFreeBondMarginal
  rw [fkFreeBondWeight_eq_two_pow_clusters,fkFreeBondWeight_eq_two_pow_clusters,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,hAmbient,h,hP,hQ]
  have hp : 0 < fkBondWeight L (fun _ => true) := ordered_domain_wire_allOpen_factor_pos S i
  change (orderedExteriorCondFactor S i * _) * (fkBondWeight J a*fkBondWeight K b) = _
  unfold C
  field_simp [hp.ne'] <;> ring

theorem ordered_domain_wire_slice_law
    (i : V → X) (s d : E → V) (sₑ dₑ : G → X) (J : E → ℝ) (K : G → ℝ) (b : G → Bool)
    (hB : 0<fkBondWeight K b) (F : (E → Bool) → ℝ) :
    let S := fkClusterSetoid sₑ dₑ b
    let L := fun _ : OrderedExteriorWirePair S i => (1:ℝ)
    finiteSliceMean
      (fkBoundarySliceWeight (Sum.elim (i∘s) sₑ) (Sum.elim (i∘d) dₑ) (Sum.elim J K))
      (fun a => F a.1) b =
      orderedFKWireSliceAverage (Sum.elim s (orderedExteriorWireSrc S i))
        (Sum.elim d (orderedExteriorWireDst S i)) (Sum.elim J L) F := by
  intro S L
  let C := (orderedExteriorCondFactor S i * fkBondWeight K b) / fkBondWeight L (fun _ => true)
  have hC : 0<C := by
    unfold C
    exact div_pos (mul_pos (by unfold orderedExteriorCondFactor; positivity) hB)
      (ordered_domain_wire_allOpen_factor_pos S i)
  have hW (a : E → Bool) := ordered_domain_wire_slice_weight i s d sₑ dₑ J K a b
  unfold orderedFKWireSliceAverage finiteSliceMean finiteSlicePartition
  simp_rw [hW]
  exact ordered_domain_exterior_scalar_cancel C hC _ F

end TFIMCKG
