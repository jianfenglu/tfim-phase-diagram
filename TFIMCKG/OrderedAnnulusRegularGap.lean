module
public import TFIMCKG.OrderedAnnulusRegularParents

/-! A good old profile supplies a qualifying contact in each
length-a in-face window. The next contact is then at most 2a
steps forward, even across a corner in the unrolled perimeter. -/
@[expose] public noncomputable section
namespace TFIMCKG

def orderedAnnulusGoodFaceWindows (L a : ℕ) (C : ℕ → Prop) : Prop :=
  ∀ q b : ℕ, 0 < b → b+a ≤ L → ∃ t, b ≤ t ∧ t < b+a ∧ C (L*q+t)

theorem orderedAnnulusGoodFaceWindows_next {L a : ℕ} {C : ℕ → Prop}
    (ha : 0 < a) (hL : a+1 ≤ L) (hC : orderedAnnulusGoodFaceWindows L a C)
    (p : ℕ) :
    ∃ q, p<q ∧ q ≤ p+2*a ∧ C q := by
  let k := (p+1)/L
  let b := (p+1)%L
  have hb : b < L := Nat.mod_lt _ (by omega)
  have hP : b+L*k=p+1 := Nat.mod_add_div (p+1) L
  by_cases hb0 : b=0
  · obtain ⟨t,ht₀,ht₁,hT⟩ := hC k 1 (by omega) (by omega)
    exact ⟨L*k+t,by omega,by omega,hT⟩
  · by_cases hb' : b+a ≤ L
    · obtain ⟨t,ht₀,ht₁,hT⟩ := hC k b (by omega) hb'
      exact ⟨L*k+t,by omega,by omega,hT⟩
    · obtain ⟨t,ht₀,ht₁,hT⟩ := hC (k+1) 1 (by omega) (by omega)
      have hAdd : L*(k+1)=L*k+L := by rw [Nat.mul_add,Nat.mul_one]
      exact ⟨L*(k+1)+t,by omega,by omega,hT⟩

theorem orderedAnnulusGoodFaceWindows_consecutive_gap {L a : ℕ} {C : ℕ → Prop}
    (ha : 0 < a) (hL : a+1 ≤ L) (hC : orderedAnnulusGoodFaceWindows L a C)
    (p q : ℕ) (hpq : p<q) (hConsecutive : ∀ t, p<t → t<q → ¬ C t) :
    q-p ≤ 2*a := by
  obtain ⟨t,ht₀,ht₁,hT⟩ := orderedAnnulusGoodFaceWindows_next ha hL hC p
  have h : q ≤ t := by
    by_contra hn
    exact hConsecutive t ht₀ (by omega) hT
  omega

end TFIMCKG
