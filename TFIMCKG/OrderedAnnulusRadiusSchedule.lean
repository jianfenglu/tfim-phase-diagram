module
public import TFIMCKG.OrderedAnnulusDecay

/-! Literal radial schedule for the local-uniqueness proof.
One quarter of n in strip widths places the last frontier strictly
between the requested scales, with Ω(n/w) rounds. -/
@[expose] public noncomputable section
namespace TFIMCKG

def orderedAnnulusStartRadius (n : ℕ) : ℕ := (9*n)/10
def orderedAnnulusRounds (n w : ℕ) : ℕ := n/(4*w)
def orderedAnnulusStageRadius (n w i : ℕ) : ℕ :=
  orderedAnnulusStartRadius n-w*i

theorem orderedAnnulus_schedule_antitone (n w : ℕ) : Antitone (orderedAnnulusStageRadius n w) := by
  intro i k hik
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left w hik) _

theorem orderedAnnulusStageRadius_le_n (n w i : ℕ) : orderedAnnulusStageRadius n w i≤n :=
  (Nat.sub_le _ _).trans (by unfold orderedAnnulusStartRadius; omega)

theorem orderedAnnulus_schedule_bounds (n w : ℕ) (hw : 0<w) (hn : 80*w≤n) :
    let N := orderedAnnulusRounds n w
    let j := orderedAnnulusStageRadius n w
    0<N ∧ n/2<j N ∧ 3*n≤5*j N ∧ 10*j N≤7*n ∧
      ∀ i<N, j i<n ∧ n≤10*(n-j i) ∧ j (i+1)=j i-w := by
  dsimp only
  let N := orderedAnnulusRounds n w
  let j := orderedAnnulusStageRadius n w
  have hN : 0<N := Nat.div_pos (by omega : 4*w≤n) (by omega : 0<4*w)
  have hd := Nat.div_mul_le_self n (4*w)
  have hd' := Nat.lt_mul_div_succ n (by omega : 0<4*w)
  have hLo : 4*(w*N)≤n := by
    have he : 4*(w*N) = (n/(4*w))*(4*w) := by unfold N orderedAnnulusRounds; ring
    rwa [he]
  have hHi : n<4*(w*N)+4*w := by
    have he : 4*(w*N)+4*w = (4*w)*(n/(4*w)+1) := by unfold N orderedAnnulusRounds; ring
    rwa [he]
  have hJ₀ : 10*j 0≤9*n := by
    unfold j orderedAnnulusStageRadius orderedAnnulusStartRadius
    omega
  have hJ₁ : 9*n<10*j 0+10 := by
    unfold j orderedAnnulusStageRadius orderedAnnulusStartRadius
    omega
  have hJN : j N = j 0-w*N := by simp [j,orderedAnnulusStageRadius]
  have hEnds : n/2<j N ∧ 3*n≤5*j N ∧ 10*j N≤7*n := by omega
  refine ⟨hN,hEnds.1,hEnds.2.1,hEnds.2.2,?_⟩
  intro i hi
  change j i<n ∧ n≤10*(n-j i) ∧ j (i+1)=j i-w
  have hMax : j i≤j 0 := orderedAnnulus_schedule_antitone n w (Nat.zero_le i)
  refine ⟨by omega,by omega,?_⟩
  change orderedAnnulusStartRadius n-w*(i+1)=(orderedAnnulusStartRadius n-w*i)-w
  rw [Nat.mul_add,Nat.mul_one,Nat.sub_sub]

theorem orderedAnnulus_schedule_rounds_real (n w : ℕ) (hw : 0<w) (hn : 80*w≤n) :
    (1/(8*(w:ℝ)))*(n:ℝ) ≤ (orderedAnnulusRounds n w:ℝ) := by
  let N := orderedAnnulusRounds n w
  have hN : 0<N := (orderedAnnulus_schedule_bounds n w hw hn).1
  have hd := Nat.lt_mul_div_succ n (by omega : 0<4*w)
  have hHi : n<4*w*(N+1) := hd
  have hP : n≤(8*w)*N := by
    calc
      n ≤ (4*w)*(N+1) := hHi.le
      _ ≤ (4*w)*(N+N) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (show 1≤N by omega) N)
      _ = (8*w)*N := by ring
  have hc : (n:ℝ)≤(8*(w:ℝ))*(N:ℝ) := by exact_mod_cast hP
  have hW : 0<(w:ℝ) := by exact_mod_cast hw
  calc
    _ = (n:ℝ)/(8*(w:ℝ)) := by rw [one_div,div_eq_mul_inv,mul_comm]
    _ ≤ _ := (div_le_iff₀ (by positivity : 0<8*(w:ℝ))).mpr (by simpa only [mul_comm] using hc)

end TFIMCKG
