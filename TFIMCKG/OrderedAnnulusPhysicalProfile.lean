module
public import TFIMCKG.OrderedAnnulusPhysicalStopping

/-! The genuine old exposed configuration, its active labels, and
the all-face good predicate as functions of those recorded bits. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

abbrev OrderedAnnulusPhysicalProfile (B M j : ℕ) :=
  orderedAnnulusRegionalEdges (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
    (orderedAnnulusSquareR B M j) → Bool

def orderedAnnulusSquareRecorded (B M j : ℕ) (w : OES B M → Bool) : OrderedAnnulusPhysicalProfile B M j :=
  orderedAnnulusRegionalProfile (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
    (orderedAnnulusSquareR B M j) w

def orderedAnnulusSquareDecoded (B M j : ℕ) (x : OrderedAnnulusPhysicalProfile B M j) : OES B M → Bool :=
  orderedAnnulusDecodeProfile (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
    (orderedAnnulusSquareR B M j) x

theorem orderedAnnulusSquareDecoded_actual (B M j : ℕ) (w : OES B M → Bool) :
    orderedAnnulusSquareDecoded B M j (orderedAnnulusSquareRecorded B M j w) =
      orderedAnnulusRegionMask (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
        (orderedAnnulusSquareR B M j) w :=
  orderedAnnulusDecodeProfile_actual _ _ _ _

def orderedAnnulusSquareGoodAt (B M j n a : ℕ) (hB : j≤B) (x : OrderedAnnulusPhysicalProfile B M j) : Prop :=
  orderedAnnulusFourFaceGood B n j M a hB (orderedAnnulusSquareDecoded B M j x)

theorem orderedAnnulusSquareGoodAt_actual (B M j n a : ℕ) (hB : j≤B) (w : OES B M → Bool) :
    orderedAnnulusSquareGoodAt B M j n a hB (orderedAnnulusSquareRecorded B M j w) ↔
      orderedAnnulusFourFaceGood B n j M a hB w := by
  unfold orderedAnnulusSquareGoodAt
  rw [orderedAnnulusSquareDecoded_actual]
  exact orderedAnnulusFourFaceGood_profile B n j M a hB w

abbrev OrderedAnnulusPhysicalLabel (B M j : ℕ) (x : OrderedAnnulusPhysicalProfile B M j) :=
  Quotient (fkClusterSetoid (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
    (orderedAnnulusSquareDecoded B M j x))

def orderedAnnulusSquareActiveAt (B M j n : ℕ) (x : OrderedAnnulusPhysicalProfile B M j) :
    Finset (OrderedAnnulusPhysicalLabel B M j x) :=
  orderedAnnulusActiveLabels (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
    (orderedAnnulusSquareDecoded B M j x) (orderedAnnulusSquareSource B M n)
    (orderedAnnulusSquareFront B M j)

theorem orderedAnnulusSquareActiveAt_card (B M j n : ℕ) (w : OES B M → Bool) :
    (orderedAnnulusSquareActiveAt B M j n (orderedAnnulusSquareRecorded B M j w)).card =
      orderedAnnulusSquareCount B M j n w := by
  exact congrArg (fun a => (orderedAnnulusActiveLabels (orderedAnnulusSquareS B M)
    (orderedAnnulusSquareD B M) a (orderedAnnulusSquareSource B M n)
    (orderedAnnulusSquareFront B M j)).card) (orderedAnnulusSquareDecoded_actual B M j w)

def orderedAnnulusPhysicalProject (B M j j' : ℕ) (hj : j'≤j)
    (x : OrderedAnnulusPhysicalProfile B M j') : OrderedAnnulusPhysicalProfile B M j :=
  orderedAnnulusProfileProject (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
    (fun _ h => hj.trans h) x

theorem orderedAnnulusPhysicalProject_actual (B M j j' : ℕ) (hj : j'≤j) (w : OES B M → Bool) :
    orderedAnnulusPhysicalProject B M j j' hj (orderedAnnulusSquareRecorded B M j' w) =
      orderedAnnulusSquareRecorded B M j w :=
  orderedAnnulusProfileProject_exposure _ _ _ _

end TFIMCKG
