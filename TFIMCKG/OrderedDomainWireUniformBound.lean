module
public import TFIMCKG.OrderedDomainWireAverage

/-! Package the usual uniform wire estimate before specializing it.
This keeps the finite carrier and normalized exterior expression
abstract during conditional-domain elaboration. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
universe u

variable {V E X G : Type u} [Fintype V] [Fintype E] [Fintype X] [Fintype G]

def OrderedUniformWireUpper (s d : E→V) (J : E→ℝ) (F : (E→Bool)→ℝ) (δ : ℝ) : Prop :=
  ∀ (U : Type u) [Fintype U] (v t : U→V) (L : U→ℝ), (∀ e,0<L e) →
    orderedFKWireSliceAverage (Sum.elim s v) (Sum.elim d t) (Sum.elim J L) F≤δ

def orderedExteriorDomainWeight (i : V→X) (s d : E→V) (S D : G→X) (J : E→ℝ) (K : G→ℝ) :=
  fkBoundarySliceWeight (Sum.elim (i∘s) S) (Sum.elim (i∘d) D) (Sum.elim J K)

def OrderedExteriorDomainUpper (i : V→X) (s d : E→V) (S D : G→X) (J : E→ℝ) (K : G→ℝ)
    (F : (E→Bool)→ℝ) (P : (G→Bool)→Prop) (δ : ℝ) : Prop :=
  let W := orderedExteriorDomainWeight i s d S D J K
  0<(∑ b,if P b then finiteSlicePartition W b else 0) →
    finiteExteriorMean W (fun a => F a.1) P≤δ

theorem ordered_domain_wire_uniform_exterior
    (s d : E→V) (J : E→ℝ) (F : (E→Bool)→ℝ) (δ : ℝ)
    (hJ : ∀ e,0≤J e) (hF : ∀ a,0≤F a)
    (hUniform : OrderedUniformWireUpper s d J F δ)
    (i : V→X) (S D : G→X) (K : G→ℝ) (P : (G→Bool)→Prop) (hK : ∀ e,0≤K e) :
    OrderedExteriorDomainUpper i s d S D J K F P δ := by
  unfold OrderedExteriorDomainUpper orderedExteriorDomainWeight
  dsimp only
  intro hZ
  apply ordered_domain_wire_exterior_bound i s d S D J K hJ hK F hF P δ hZ
  intro b _ _
  let ext := fkClusterSetoid S D b
  exact hUniform (OrderedExteriorWirePair ext i) (orderedExteriorWireSrc ext i)
    (orderedExteriorWireDst ext i) (fun _=>1) (fun _=>by norm_num)

end TFIMCKG
