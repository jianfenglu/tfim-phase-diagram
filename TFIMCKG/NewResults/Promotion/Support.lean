module

public import TFIMCKG.NewResults.Promotion.Neutral
public import TFIMCKG.NewResults.Flags.Join
public import TFIMCKG.NewResults.Flags.Vertical
import TFIMCKG.NewResults.Currents.Visits

/-!
# From complete-rod flags to neutral support

Appendix J.3.3, p. 124, L5012–5015. Two visits to a flagged rod
have the same color, even when they occur at different mesh times.
Any further open bonds only restrict the compatible colorings.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {w h M : ℕ}

/-- Evenness using only full reserve rods suffices for the actual union
of both masks and the reserve, with no parity constraint on the masks. -/
theorem supportNeutral_of_flagsEven (P Q ω : CylinderShape w h M) :
    let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := h))
    let d := graphFKDst (M := M) (cylinderDst (w := w) (h := h))
    let p := transverseSwap w h M
    let t : SkeletonPair w h M := (chargedShapes s d P p, chargedShapes s d Q p)
    FlagsEven (fun (v : ListedVertex t) x => visitsRod x (listedShape t v))
      univ (fullRodFlags ω) →
      supportNeutral s d (exteriorSpinXor P Q) (P ⊔ Q ⊔ ω) p := by
  intro s d p t hEven
  apply (supportNeutral_iff_listedShape P Q ω p).mpr
  intro c hc
  have hP : fkColorCompatible s d P c := fun e he => hc e (by simp [he])
  have hQ : fkColorCompatible s d Q c := fun e he => hc e (by simp [he])
  have hω : fkColorCompatible s d ω c := fun e he => hc e (by simp [he])
  have hl (v : ListedVertex t) {y} (hy : y ∈ shapeVertices s d (listedShape t v)) :
      shapeLabel s d c (listedShape t v) = c y := by
    cases v with
    | inl A => exact shapeLabel_eq_of_mem_chargedShapes hP A.property hy
    | inr A => exact shapeLabel_eq_of_mem_chargedShapes hQ A.property hy
  apply hEven (fun v => shapeLabel s d c (listedShape t v))
  rintro v _ u _ x ⟨i,hi⟩ ⟨j,hj⟩ hx
  have hw : allVertical {x} ω := by
    intro y hy
    rw [mem_singleton.mp hy]
    exact (fullRodFlags_eq_true ω x).mp hx
  refine (hl v hi).trans (Eq.trans ?_ (hl u hj).symm)
  exact hw.color_eq hω (mem_singleton_self x) rfl

end TFIMCKG
