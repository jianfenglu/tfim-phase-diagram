module
public import TFIMCKG.DisorderedResamplingReadout
/-! Optional stopping for the finite, exactly normalized binary
resampling exploration, without assuming a stopping-time theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG

variable {S : Type*}

def disorderedStoppedMean (p : ℝ) (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool)
    (out : ℕ→S→ℝ) : ℕ→ℕ→S→ℝ
  | 0,t,s => out t s
  | n+1,t,s => if stop t s then out t s else
    (1-p)*disorderedStoppedMean p next stop out n (t+1) (next t s false) +
         p*disorderedStoppedMean p next stop out n (t+1) (next t s true)

theorem disorderedStoppedMean_exact (p : ℝ) (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool)
    (D : ℕ→S→ℝ)
    (hStep : ∀ t s, D t s = (1-p)*D (t+1) (next t s false) + p*D (t+1) (next t s true))
    (n t : ℕ) (s : S) :
    disorderedStoppedMean p next stop D n t s=D t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    rw [disorderedStoppedMean]
    split
    · rfl
    · rw [ih,ih,←hStep]

theorem disorderedStoppedMean_majorant (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool)
    (D B : ℕ→S→ℝ) {n t : ℕ} {s : S}
    (H : ∀ j u, |D j u|≤B j u) :
    |disorderedStoppedMean p next stop D n t s| ≤ disorderedStoppedMean p next stop B n t s := by
  induction n generalizing t s with
  | zero => exact H t s
  | succ n ih =>
    rw [disorderedStoppedMean,disorderedStoppedMean]
    split
    · exact H t s
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hp1)]
      exact add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp1))
        (mul_le_mul_of_nonneg_left ih hp)

theorem disorderedStoppedMean_linear (p : ℝ) (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool)
    (F G : ℕ→S→ℝ) (a b : ℝ) {n t : ℕ} {s : S} :
    disorderedStoppedMean p next stop (fun j u=>a*F j u+b*G j u) n t s =
      a*disorderedStoppedMean p next stop F n t s+
      b*disorderedStoppedMean p next stop G n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    simp only [disorderedStoppedMean]
    split
    · rfl
    · rw [ih,ih]
      ring

def disorderedStoppedMass (p : ℝ) (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool)
    (E : ℕ→S→Bool) :=
  disorderedStoppedMean p next stop (fun t s=>if E t s then (1:ℝ) else 0)

theorem disorderedStoppedComparison (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool)
    (D : ℕ→S→ℝ) (small large : ℕ→S→Bool) (a b : ℝ)
    (hStep : ∀ t s,D t s = (1-p)*D (t+1) (next t s false)+p*D (t+1) (next t s true))
    (hTerminal : ∀ t s, |D t s| ≤ a*(if small t s then 1 else 0)+b*(if large t s then 1 else 0))
    (n t : ℕ) (s : S) :
    |D t s| ≤ a*disorderedStoppedMass p next stop small n t s +
      b*disorderedStoppedMass p next stop large n t s := by
  rw [←disorderedStoppedMean_exact p next stop D hStep n t s]
  unfold disorderedStoppedMass
  rw [←disorderedStoppedMean_linear]
  exact disorderedStoppedMean_majorant p hp hp1 next stop D _ hTerminal

/-- The invariant is only needed on visited states; the size/variation
bill is used only where the exploration actually ends. -/
theorem disorderedStoppedMean_terminal_majorant (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool) (D B : ℕ→S→ℝ) (R : ℕ→ℕ→S→Prop)
    (hR : ∀ n t s, R (n+1) t s → stop t s=false → ∀ b,R n (t+1) (next t s b))
    (hB : ∀ n t s,R n t s → (n=0 ∨ stop t s=true) → |D t s|≤B t s)
    {n t : ℕ} {s : S} (hStart : R n t s) :
    |disorderedStoppedMean p next stop D n t s|≤disorderedStoppedMean p next stop B n t s := by
  induction n generalizing t s with
  | zero => exact hB 0 t s hStart (Or.inl rfl)
  | succ n ih =>
    by_cases hs : stop t s=true
    · simpa [disorderedStoppedMean,hs] using hB (n+1) t s hStart (Or.inr hs)
    · have hf : stop t s=false := by cases hh : stop t s <;> simp_all
      simp only [disorderedStoppedMean,hf,Bool.false_eq_true,ite_false]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hp1)]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih (hR n t s hStart hf false)) (sub_nonneg.mpr hp1))
        (mul_le_mul_of_nonneg_left (ih (hR n t s hStart hf true)) hp)

theorem disorderedStoppedComparison_terminal (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool)
    (D : ℕ→S→ℝ) (small large : ℕ→S→Bool) (a b : ℝ) (R : ℕ→ℕ→S→Prop)
    (hStep : ∀ t s,D t s = (1-p)*D (t+1) (next t s false)+p*D (t+1) (next t s true))
    (hR : ∀ n t s, R (n+1) t s → stop t s=false → ∀ b,R n (t+1) (next t s b))
    (hTerminal : ∀ n t s,R n t s → (n=0 ∨ stop t s=true) →
      |D t s| ≤ a*(if small t s then 1 else 0)+b*(if large t s then 1 else 0))
    {n t : ℕ} {s : S} (hStart : R n t s) :
    |D t s| ≤ a*disorderedStoppedMass p next stop small n t s +
      b*disorderedStoppedMass p next stop large n t s := by
  rw [←disorderedStoppedMean_exact p next stop D hStep n t s]
  unfold disorderedStoppedMass
  rw [←disorderedStoppedMean_linear]
  exact disorderedStoppedMean_terminal_majorant p hp hp1 next stop D _ R hR hTerminal hStart

end TFIMCKG
