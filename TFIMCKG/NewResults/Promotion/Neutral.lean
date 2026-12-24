module

public import TFIMCKG.NewResults.Promotion.Labels
public import TFIMCKG.NewResults.Contacts.Family
import TFIMCKG.NewResults.Charge.Detect

/-!
# Testing support neutrality on the two lists of charged shapes

Appendix J.3.3, p. 124, L5012–5015. The same shape can occur in both
lists. Its two occurrences are separate terms in the binary sum.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {w h M : ℕ}

/-- A support coloring tests the xor by adding the bits of all listed vertices. -/
theorem supportNeutral_iff_listedShape (P Q ω p : CylinderShape w h M) :
    let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := h))
    let d := graphFKDst (M := M) (cylinderDst (w := w) (h := h))
    let t : SkeletonPair w h M := (chargedShapes s d P p, chargedShapes s d Q p)
    supportNeutral s d (exteriorSpinXor P Q) (P ⊔ Q ⊔ ω) p ↔
      ∀ c, fkColorCompatible s d (P ⊔ Q ⊔ ω) c →
        ∑ v : ListedVertex t, binaryBit (shapeLabel s d c (listedShape t v)) = 0 := by
  intro s d t
  rw [supportNeutral, sup_eq_right.mpr (xor_le_union P Q ω)]
  refine forall_congr' fun c => forall_congr' fun hc => ?_
  have hP : fkColorCompatible s d P c := fun e he => hc e (by simp [he])
  have hQ : fkColorCompatible s d Q c := fun e he => hc e (by simp [he])
  conv_rhs => rw [Fintype.sum_sum_type]
  simp only [listedShape, Sum.elim_inl, Sum.elim_inr]
  rw [sum_coe_sort t.1 (fun A => binaryBit (shapeLabel s d c A)),
    sum_coe_sort t.2 (fun A => binaryBit (shapeLabel s d c A))]
  simp only [t, sum_shapeLabel_chargedShapes hP, sum_shapeLabel_chargedShapes hQ,
    exteriorSpinXor, binaryBit_xor, add_mul, sum_add_distrib]

end TFIMCKG
