module

public import TFIMCKG.Unconditional.Unique.Finite
public import TFIMCKG.Unconditional.Unique.PairLimit
public import TFIMCKG.Unconditional.Unique.Atoms

/-!
# Local dyadic observations control the free and wired pair difference

The two finite boxes used here have the same set of physical links.
Each has radius r+1. The wired box identifies all points on its outer
shell. A fixed smaller support of radius b suffices for every comparison.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Unique
open MeasureTheory Filter
open scoped Classical Topology

abbrev Label (b : ℕ) := (OrderedRectBond (2*b) (2*b) ⊕ Site (2*b+1)) × ℕ

def ambient (b n : ℕ) (S : Finset (Label b)) (z : S) :
    OrderedFKDyadicIndex OrderedFKAmbientTag :=
  (orderedFKCenteredTag b z.val.1, n, z.val.2)

variable {R b n dx dy M w : ℕ} {K g : ℝ}

def embedded (fit : OrderedDisplacedSquareFit b R dx dy)
    (n : ℕ) (S : Finset (Label b)) (z : S) : LocalIndex R :=
  coord (orderedFKCenteredSiteEmbedding fit) (orderedFKCenteredBondEmbedding fit) n z.val

theorem embedded_eq (fit : OrderedDisplacedSquareFit b R dx dy)
    (hc : orderedDisplacedSquareCenter b R dx dy = 0) (n : ℕ) (S : Finset (Label b)) (z : S) :
    (orderedFKCenteredTag R (embedded fit n S z).1, (embedded fit n S z).2) = ambient b n S z :=
  Prod.ext (orderedFKCenteredEmbedding_tag fit hc z.val.1) rfl

section Rectangle
variable (fit : OrderedDisplacedSquareFit b R dx dy)
    (hK : 0 < K) (hg : 0 < g) (p q : OrderedContinuumFKPoint)
    (x y : Site (2*b+1)) (S : Finset (Label b)) (hS : ∀ z ∈ S, valid n z)
    (hpair : ∀ a : Site (2*b+1) → ℕ → Bool,
      (∏ z ∈ S, sign orderedRectBondSrc orderedRectBondDst a z) =
        spin (a x (index n p.2.val)) * spin (a y (index n q.2.val)))
include hS hpair hK hg

private theorem expansion {T : ℕ → Type} [∀ M, Fintype (T M)]
    (π : ∀ M, Nodes R M → T M) (hM : M+1 = 2^n*w) :
    |meshPair R K g π p q (orderedFKCenteredSiteEmbedding fit x)
        (orderedFKCenteredSiteEmbedding fit y) M -
      ∑ a, estimate M n w K g S a * meshAtom R K g π (embedded fit n S) a M| ≤
      error (Fintype.card (Site (2*b+1))) n g := by
  rw [← read_by_atoms]
  exact mesh_error orderedRectBondSrc orderedRectBondDst orderedRectBondSrc orderedRectBondDst
    (orderedFKCenteredSiteEmbedding fit) (orderedFKCenteredBondEmbedding fit)
    (orderedFKCenteredEmbedding_incidence fit) (π M) hM hK hg x y
    p.2.property q.2.property S hS hpair

private theorem comparison {T U : ℕ → Type} [∀ M, Fintype (T M)] [∀ M, Fintype (U M)]
    {π : ∀ M, Nodes R M → T M} {ρ : ∀ M, Nodes R M → U M}
    {μ ν : Measure OrderedFKAmbientDyadicCode} {A B : ℝ}
    (hc : orderedDisplacedSquareCenter b R dx dy = 0)
    (hμ : MeshLimit R K g hK.le hg μ π) (hν : MeshLimit R K g hK.le hg ν ρ)
    (hA : Tendsto (meshPair R K g π p q (orderedFKCenteredSiteEmbedding fit x)
      (orderedFKCenteredSiteEmbedding fit y)) atTop (𝓝 A))
    (hB : Tendsto (meshPair R K g ρ p q (orderedFKCenteredSiteEmbedding fit x)
      (orderedFKCenteredSiteEmbedding fit y)) atTop (𝓝 B)) :
    |A-B| ≤ 2 * error (Fintype.card (Site (2*b+1))) n g +
      cap n K g ^ S.card *
        ∑ a, |μ.real (atomEvent (ambient b n S) a) - ν.real (atomEvent (ambient b n S) a)| := by
  have he := embedded_eq fit hc n S
  refine limit_difference n hA hB (hμ.atom _ _ he) (hν.atom _ _ he) ?_
  intro M w hM
  exact ⟨estimate M n w K g S,
    expansion fit hK hg p q x y S hS hpair π hM,
    expansion fit hK hg p q x y S hS hpair ρ hM, estimate_bound hM hK hg S⟩

end Rectangle


theorem comparison_boxes {r : ℕ} (hr : b ≤ r) (hK : 0 < K) (hg : 0 < g)
    (p q : OrderedContinuumFKPoint) (x y : Site (2*b+1))
    (hx : orderedCenteredPhysicalSite b x = p.1) (hy : orderedCenteredPhysicalSite b y = q.1)
    (X Y : Site (2*r+1))
    (hX : orderedCenteredPhysicalSite r X = p.1) (hY : orderedCenteredPhysicalSite r Y = q.1)
    (S : Finset (Label b)) (hS : ∀ z ∈ S, valid n z)
    (hpair : ∀ a : Site (2*b+1) → ℕ → Bool,
      (∏ z ∈ S, sign orderedRectBondSrc orderedRectBondDst a z) =
        spin (a x (index n p.2.val)) * spin (a y (index n q.2.val))) :
    let μ := orderedFKAmbientWiredShellDyadicLaw r K hK.le g hg
    let ν := orderedFKAmbientFreeDyadicLaw (r+1) K hK.le g hg
    |μ.real (orderedFKAmbientHaloUpperPair r p q X Y) -
      ν.real (orderedFKAmbientInsideConnection (r+1) p q)| ≤
        2 * error (Fintype.card (Site (2*b+1))) n g +
        cap n K g ^ S.card *
          ∑ a, |μ.real (atomEvent (ambient b n S) a) - ν.real (atomEvent (ambient b n S) a)| := by
  obtain ⟨dx,dy,fit,hc⟩ := orderedFKCenteredFit b (r+1) (Nat.lt_succ_of_le hr)
  have h₁ := (orderedFKCenteredSiteEmbedding_physical fit hc x).trans hx
  have h₂ := (orderedFKCenteredSiteEmbedding_physical fit hc y).trans hy
  refine comparison fit hK hg p q x y S hS hpair hc (wired_limit r K g hK.le hg)
    (free_limit (r+1) K g hK.le hg) ?_
    (free_pair (r+1) K g hK.le hg p q _ _ h₁ h₂)
  have e₁ := orderedCenteredPhysicalSite_inj (r+1)
    (h₁.trans ((orderedCenteredDLR_innerPhysical (Nat.lt_succ_self r) X).trans hX).symm)
  have e₂ := orderedCenteredPhysicalSite_inj (r+1)
    (h₂.trans ((orderedCenteredDLR_innerPhysical (Nat.lt_succ_self r) Y).trans hY).symm)
  rw [e₁, e₂]
  exact wired_pair r K g hK.le hg p q X Y hX hY

end TFIMCKG.Unique
