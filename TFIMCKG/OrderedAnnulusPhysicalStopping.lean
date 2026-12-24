module
public import TFIMCKG.OrderedAnnulusDependentTests
public import TFIMCKG.OrderedAnnulusFourFaceRate
public import TFIMCKG.OrderedAnnulusInitialFrontier
public import TFIMCKG.OrderedAnnulusMeshTerminal

/-! Physical fixed-box instantiation of the stopped recursion.
Per-profile certificates are separate from normalization, endpoints,
and the true initial frontier mass. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 850000

abbrev OES (B M : ℕ) := OrderedAnnulusRectEdge (2*B) (2*B) M
abbrev OVS (B M : ℕ) := OrderedAnnulusRectVertex (2*B) (2*B) M

def orderedAnnulusSquareS (B M : ℕ) : OES B M → OVS B M :=
  graphFKSrc (@orderedRectBondSrc (2*B) (2*B))
def orderedAnnulusSquareD (B M : ℕ) : OES B M → OVS B M :=
  graphFKDst (@orderedRectBondDst (2*B) (2*B))
def orderedAnnulusSquareK (B M : ℕ) (K g : ℝ) : OES B M → ℝ :=
  graphFKCoupling M (fun _ => K) g

def orderedAnnulusSquareR (B M j : ℕ) (z : OVS B M) : Prop :=
  j≤orderedAnnulusSiteRadius (B,B) z.1
def orderedAnnulusSquareFront (B M j : ℕ) (z : OVS B M) : Prop :=
  orderedAnnulusNoncorner (B,B) j z.1
def orderedAnnulusSquareSource (B M n : ℕ) (z : OVS B M) : Prop :=
  orderedAnnulusSiteRadius (B,B) z.1=n

def orderedAnnulusSquareMask (B r : ℕ) (e : OrderedRectBond (2*B) (2*B)) : Bool :=
  decide (orderedAnnulusSiteRadius (B,B) (orderedRectBondSrc e)≤r ∧
    orderedAnnulusSiteRadius (B,B) (orderedRectBondDst e)≤r)

def orderedAnnulusSquareFail (B M n : ℕ) (w : OES B M → Bool) : Prop :=
  orderedMeshTwoArmFailure orderedRectBondSrc orderedRectBondDst
    (orderedAnnulusSquareMask B n)
    (fun u => orderedAnnulusSiteRadius (B,B) u≤n/2)
    (fun u => orderedAnnulusSiteRadius (B,B) u=n) w

def orderedAnnulusSquareCount (B M j n : ℕ) (w : OES B M → Bool) : ℕ :=
  let s := orderedAnnulusSquareS B M
  let d := orderedAnnulusSquareD B M
  (orderedAnnulusActiveLabels s d (orderedAnnulusRegionMask s d (orderedAnnulusSquareR B M j) w)
    (orderedAnnulusSquareSource B M n) (orderedAnnulusSquareFront B M j)).card

theorem orderedAnnulus_square_fail_count (B M n j : ℕ) (hr : n/2<j) (hjn : j≤n)
    (w : OES B M → Bool) :
    orderedAnnulusSquareFail B M n w → 2≤orderedAnnulusSquareCount B M j n w :=
  orderedAnnulusMeshTwoArm_squareTerminal (B,B) (n/2) j n hr hjn (orderedAnnulusSquareMask B n) w

theorem orderedAnnulus_square_initial (B M j n : ℕ) (hj : 0<j)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) :
    orderedAnnulusSquareAverage B M K g
      (fun w => ((orderedAnnulusSquareCount B M j n w-1:ℕ):ℝ)) ≤
      ((2*(2*B+2*B+2):ℕ):ℝ)*(1+2*g) := by
  let F := orderedAnnulusFrontierSites (2*B) (2*B) (B,B) j
  have hF : ∀ z : OVS B M, orderedAnnulusSquareFront B M j z → z.1∈F := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
  have hR : ∀ u∈F, ∀ t : Fin (M+1), orderedAnnulusSquareR B M j (u,t) := by
    intro u hu _
    exact (orderedAnnulusFrontierSites_radius hu).ge
  have hh := orderedAnnulusInitialFrontier_expected (@orderedRectBondSrc (2*B) (2*B))
    (@orderedRectBondDst (2*B) (2*B)) (fun _ => K) g (fun _ => hK) hg
    (orderedAnnulusSquareR B M j) (orderedAnnulusSquareSource B M n) (orderedAnnulusSquareFront B M j)
    F hF hR
  have hc : (F.card:ℝ)≤((2*(2*B+2*B+2):ℕ):ℝ) := by
    exact_mod_cast orderedAnnulusFrontierSites_card (2*B) (2*B) (B,B) j hj
  exact hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))

end TFIMCKG
