module

public import TFIMCKG.NewResults.Currents.Support

/-!
# Spatial periods and the binary intersection test

I.2.2, L4556, and I.3.2, L4606–4614. A vertex indexes one rod.
The two commuting steps specify the oriented bonds of the quotient.
Seam tests are binary edge labels with zero sum around each face.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {R : Type}

/-- The positive horizontal and vertical steps, in that order. -/
structure SpatialGrid (R : Type) where
  X : Equiv.Perm R
  Y : Equiv.Perm R
  commute : ∀ r, X (Y r) = Y (X r)
  connected : ∀ f : R → ZMod 2, (∀ r, f (X r) = f r) →
    (∀ r, f (Y r) = f r) → ∀ i j, f i = f j

namespace SpatialGrid

variable (G : SpatialGrid R)

def src : R ⊕ R → R := Sum.elim id id

def dst : R ⊕ R → R := Sum.elim G.X G.Y

def Flat (a : R ⊕ R → ZMod 2) : Prop :=
  ∀ r, a (.inl r) + a (.inr (G.X r)) + a (.inr r) + a (.inl (G.Y r)) = 0

variable [Fintype R]

def cup (a b : R ⊕ R → ZMod 2) :=
  ∑ r, (a (.inl r) * b (.inr (G.X r)) + a (.inr r) * b (.inl (G.Y r)))

/-- An ordered basis of binary seam labels. -/
structure Periods (p q : R ⊕ R → Bool) : Prop where
  flat₁ : G.Flat (binaryBit ∘ p)
  flat₂ : G.Flat (binaryBit ∘ q)
  xx : G.cup (binaryBit ∘ p) (binaryBit ∘ p) = 0
  xy : G.cup (binaryBit ∘ p) (binaryBit ∘ q) = 1
  yx : G.cup (binaryBit ∘ q) (binaryBit ∘ p) = 1
  yy : G.cup (binaryBit ∘ q) (binaryBit ∘ q) = 0

def flux (F : R ⊕ R → ZMod 2) (p : R ⊕ R → Bool) :=
  ∑ e, F e * binaryBit (p e)

end SpatialGrid
end TFIMCKG
