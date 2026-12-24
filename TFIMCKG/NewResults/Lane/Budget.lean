module

public import TFIMCKG.NewResults.Lane.Joint

/-!
# Numerical choices for the shifted rectangles

Appendix J.8.4, L5337–5349. The template count and trial count
precede the hitting budget n. Fix the aspect as an integer multiple
of that budget. No limit uniform in the aspect is used.
-/

public noncomputable section
namespace TFIMCKG.Lane
open scoped Classical

theorem small_cost (N m : ℕ) (K g : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧ listCost N m n K g ε < δ/2 := by
  let C : ℝ := Fintype.card (Template N) * ((6*m : ℕ) : ℝ)
  let D := C * (392 * Real.exp (8*K+2*g))
  have hc : 0 ≤ C := by unfold C; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (D / (δ/4))
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hl : D / n < δ/4 := (div_lt_iff₀ hn').mpr ((div_lt_iff₀' (by positivity)).mp hn)
  let R := 99*C*n
  have hr : 0 ≤ R := by unfold R; positivity
  let ε := (δ/4)/(R+1)
  have he : 0 < ε := by unfold ε; positivity
  have hu : R*ε < δ/4 := by
    calc
      _ < (R+1)*ε := mul_lt_mul_of_pos_right (by linarith) he
      _ = δ/4 := mul_div_cancel₀ _ (by positivity)
  refine ⟨n,by exact_mod_cast hn',ε,he,?_⟩
  have heq : listCost N m n K g ε = R*ε + D/n := by
    unfold listCost fee R D C
    ring
  rw [heq]
  linarith only [hl,hu]

variable {A m n b : ℕ}

def aspect (A m n : ℕ) := 10*A*(6*m*n)

theorem aspect_large (hA : 5 ≤ A) (hm : 1 ≤ m) (hn : 1 ≤ n) : 2 ≤ aspect A m n := by
  have hl : 1 ≤ 6*m*n := Nat.mul_pos (by omega) hn
  exact le_trans (by omega : 2 ≤ 10*A) (Nat.le_mul_of_pos_right _ hl)

theorem dimensions (hA : 5 ≤ A) (hm : 1 ≤ m) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    let T := aspect A m n
    let L := 12*T*b
    let d := (6*m)*(n*b)
    L = 120*A*d ∧ A ≤ L ∧ 40*d ≤ T*b ∧ 20*d ≤ L/A-1 ∧ 6*(n*b) ≤ d := by
  intro T L d
  have hd : 1 ≤ d := Nat.mul_pos (by omega : 1 ≤ 6*m) (Nat.mul_pos hn hb)
  have he : T*b = 10*A*d := by unfold T aspect d; ring
  have hL : L = 120*A*d := by unfold L; rw [Nat.mul_assoc,he]; ring
  have h₁ := Nat.le_mul_of_pos_right (120*A) hd
  have h₂ := Nat.mul_le_mul_right d (by omega : 40 ≤ 10*A)
  have h₃ : L/A = 120*d := by
    rw [hL,show 120*A*d = A*(120*d) by ring,Nat.mul_div_cancel_left _ (by omega)]
  exact ⟨hL,by omega,by omega,by omega,Nat.mul_le_mul_right _ (by omega)⟩

end TFIMCKG.Lane
