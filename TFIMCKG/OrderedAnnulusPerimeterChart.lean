module
public import TFIMCKG.OrderedAnnulusRotatedCorner
public import TFIMCKG.OrderedAnnulusRotatedStraight

/-! Directed short routes in the unrolled square perimeter. A
route shorter than one side has zero or one transverse turn,
including the wrap from the fourth side to the first. -/
@[expose] public noncomputable section
namespace TFIMCKG

def orderedAnnulusFaceIndex (j p : ℕ) : ℕ := p / (2*j)
def orderedAnnulusFaceOffset (j p : ℕ) : ℕ := p % (2*j)

private theorem orderedAnnulusDivMod_shift {L x k : ℕ} (hL : 0 < L) (hx : x < L) :
    (x+L*k)/L = k ∧ (x+L*k)%L = x := by
  constructor
  · rw [Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt hx,Nat.zero_add]
  · rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

/-- Exact one-side/two-side decomposition of the oriented distance,
not an asymptotic or a bound with an unresolved number of corners. -/
theorem orderedAnnulus_shortPerimeter_segments {j p l : ℕ}
    (hj : 0 < j) (hl : l < 2*j) :
    (orderedAnnulusFaceIndex j (p+l) = orderedAnnulusFaceIndex j p ∧
      orderedAnnulusFaceOffset j (p+l) = orderedAnnulusFaceOffset j p+l) ∨
    (orderedAnnulusFaceIndex j (p+l) = orderedAnnulusFaceIndex j p+1 ∧
      (2*j-orderedAnnulusFaceOffset j p)+orderedAnnulusFaceOffset j (p+l) = l) := by
  let L := 2*j
  let x := p%L
  let q := p/L
  have hL : 0 < L := by dsimp [L]; omega
  have hx : x < L := Nat.mod_lt _ hL
  have hp : x+L*q = p := Nat.mod_add_div p L
  have h₁ : p+l = (x+l)+L*q := by rw [← hp]; omega
  change ((p+l)/L = q ∧ (p+l)%L = x+l) ∨
    ((p+l)/L = q+1 ∧ (L-x)+(p+l)%L = l)
  rw [h₁]
  by_cases hs : x+l < L
  · exact Or.inl (orderedAnnulusDivMod_shift hL hs)
  · right
    have h₂ : x+l-L < L := by dsimp [L] at *; omega
    have h₃ : x+l+L*q = (x+l-L)+L*(q+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    rw [h₃]
    obtain ⟨ha,hb⟩ := orderedAnnulusDivMod_shift hL h₂ (k:=q+1)
    exact ⟨ha,by rw [hb]; omega⟩

/-- Lifting a contact index around a full perimeter does not change
the within-face coordinate and adds one complete turn to its face. -/
theorem orderedAnnulus_perimeter_wrap {j p : ℕ} (hj : 0 < j) :
    orderedAnnulusFaceIndex j (p+8*j) = orderedAnnulusFaceIndex j p+4 ∧
      orderedAnnulusFaceOffset j (p+8*j) = orderedAnnulusFaceOffset j p := by
  have h : p+8*j = p+(2*j)*4 := by omega
  unfold orderedAnnulusFaceIndex orderedAnnulusFaceOffset
  rw [h,Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left]
  exact ⟨rfl,rfl⟩

/-- A reference rate that costs at most exp(-zeta * step) per block
pays exp(-zeta * l) along any segment with total block length at
most l, with no volume or number-of-patches constant. -/
theorem orderedAnnulus_blockExponent {r ζ : ℝ} {step blocks l : ℕ}
    (hζ : 0 ≤ ζ) (hR : Real.exp (-ζ*(step:ℝ)) ≤ r)
    (hL : blocks*step ≤ l) :
    Real.exp (-ζ*(l:ℝ)) ≤ r^blocks := by
  have h0 : 0 ≤ (Real.exp (-ζ*(step:ℝ))) := (Real.exp_pos _).le
  have h1 : (blocks:ℝ)*(step:ℝ) ≤ (l:ℝ) := by exact_mod_cast hL
  have h2 := pow_le_pow_left₀ h0 hR blocks
  rw [← Real.exp_nat_mul] at h2
  apply le_trans _ h2
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left h1 hζ]

end TFIMCKG
