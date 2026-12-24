module
public import TFIMCKG.OrderedDomainWireUniformBound
public import TFIMCKG.OrderedAnnulusUniformCollar

/-! Square application of the abstract conditional-domain transport.
The Trotter parameters do not get re-expanded while applying the
tower theorem. No extra local uniqueness assumption is introduced. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators
set_option maxHeartbeats 400000

def orderedAnnulusSquareFailureIndicator (B M n : ℕ) (a : OES B M→Bool) : ℝ :=
  if orderedAnnulusSquareFail B M n a then 1 else 0

theorem orderedAnnulusSquareFailureIndicator_nonneg (B M n : ℕ) (a : OES B M→Bool) :
    0≤orderedAnnulusSquareFailureIndicator B M n a := by
  unfold orderedAnnulusSquareFailureIndicator
  split <;> norm_num

theorem orderedAnnulus_square_exterior_at_mesh (B M n : ℕ) (K g δ : ℝ)
    (hK : 0≤K) (hg : 0<g)
    (hMesh : OrderedUniformWireUpper (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
      (orderedAnnulusSquareK B M K g) (orderedAnnulusSquareFailureIndicator B M n) δ)
    {X G : Type} [Fintype X] [Fintype G]
    (i : OVS B M→X) (S D : G→X) (J : G→ℝ) (P : (G→Bool)→Prop) (hJ : ∀ e,0≤J e) :
    OrderedExteriorDomainUpper i (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
      S D (orderedAnnulusSquareK B M K g) J (orderedAnnulusSquareFailureIndicator B M n) P δ := by
  exact ordered_domain_wire_uniform_exterior _ _ _ _ _
    (graphFKCoupling_nonneg M _ g hg (fun _=>hK))
    (orderedAnnulusSquareFailureIndicator_nonneg B M n) hMesh i S D J P hJ

theorem orderedAnnulus_square_exterior_eventually_thin (B n : ℕ) (K g δ : ℝ)
    (hK : 0≤K) (hg : 0<g)
    (hMesh : ∀ᶠ M : ℕ in atTop,
      OrderedUniformWireUpper (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
        (orderedAnnulusSquareK B M K g) (orderedAnnulusSquareFailureIndicator B M n) δ) :
    ∀ᶠ M : ℕ in atTop, ∀ (X G : Type) [Fintype X] [Fintype G]
      (i : OVS B M→X) (S D : G→X) (J : G→ℝ) (P : (G→Bool)→Prop), (∀ e,0≤J e) →
      OrderedExteriorDomainUpper i (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
        S D (orderedAnnulusSquareK B M K g) J (orderedAnnulusSquareFailureIndicator B M n) P δ :=
  hMesh.mono (fun M hM _ _ _ _ i S D J P hJ =>
    orderedAnnulus_square_exterior_at_mesh B M n K g δ hK hg hM i S D J P hJ)

end TFIMCKG
