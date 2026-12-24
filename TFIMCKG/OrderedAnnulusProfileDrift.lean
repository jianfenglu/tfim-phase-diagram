module
public import TFIMCKG.OrderedAnnulusContactUniform
public import TFIMCKG.OrderedAnnulusIteration

/-! Staged FK drift with the actual exterior profile held fixed.
Tests may be chosen after this exposure and may overlap. Each
uniform trial is evaluated only on the outside-readable fiber. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 650000

variable {E V X I : Type*} [Fintype E] [Fintype V] [Fintype X]

theorem orderedAnnulus_profile_drift
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (profile : (E → Bool) → X) (Old : X → ℕ) (Next : (E → Bool) → ℕ)
    (Past Good : X → Prop) (Tests : X → Finset I)
    (B : X → I → (E → Bool) → Prop) (S : X → I → Finset E)
    (p : ℝ) (hp : p ≤ 1)
    (hT : ∀ x, Past x → Good x → (Tests x).card = Old x-1)
    (hUnread : ∀ x, Past x → Good x → ∀ i ∈ Tests x, ∀ e ∈ S x i,
      orderedFKDoesNotRead (fun ω => profile ω=x) e)
    (hTrial : ∀ x, Past x → Good x → ∀ i ∈ Tests x,
      orderedFKUniformTrial s d J (S x i) (B x i) p)
    (hDrop : ∀ x, Past x → Good x → ∀ ω, profile ω=x →
      Next ω ≤ Old x-((Tests x).filter (fun i => B x i ω)).card) :
    (∑ ω, if Past (profile ω) ∧ Good (profile ω) then
      fkFreeBondMarginal s d J ω*((Next ω-1:ℕ):ℝ) else 0) ≤
      (1-p)*(∑ ω, if Past (profile ω) then
        fkFreeBondMarginal s d J ω*((Old (profile ω)-1:ℕ):ℝ) else 0) := by
  let W := fkFreeBondMarginal s d J
  have hW (ω) : 0 ≤ W ω := fkFreeBondMarginal_nonneg s d J hJ ω
  let Wf (x : X) (ω : E → Bool) := if profile ω=x then W ω else 0
  have hFiber (x) (hx : Past x) (hg : Good x) :
      (∑ ω, Wf x ω*((Next ω-1:ℕ):ℝ)) ≤
        (1-p)*((Old x-1:ℕ):ℝ)*(∑ ω,Wf x ω) := by
    let n (ω : E → Bool) := if profile ω=x then Next ω else 0
    have hMass (i) (hi : i ∈ Tests x) :
        p*(∑ ω,Wf x ω) ≤ ∑ ω, if B x i ω then Wf x ω else 0 := by
      have h := hTrial x hx hg i hi (fun ω => profile ω=x) (hUnread x hx hg i hi)
      unfold orderedFKEventMass at h
      change p*(∑ ω,Wf x ω) ≤ ∑ ω, @ite ℝ (profile ω=x ∧ B x i ω) (Classical.propDecidable _) (W ω) 0 at h
      apply h.trans_eq
      apply Finset.sum_congr rfl
      intro ω _
      by_cases ha : profile ω=x <;> by_cases hb : B x i ω <;> simp [Wf,ha,hb]
    have h := orderedAnnulus_success_linear_drift (Wf x)
      (fun ω => by unfold Wf; split <;> simp_all [hW ω]) (Old x) n
      (Tests x) (hT x hx hg) (B x) p hMass (by
        intro ω
        by_cases hh : profile ω=x
        · simpa [n,hh] using hDrop x hx hg ω hh
        · simp [n,hh])
    apply le_trans _ h
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro ω _
    by_cases he : profile ω=x <;> simp [Wf,n,he]
  have hEvery (x : X) :
      (@ite ℝ (Past x ∧ Good x) (Classical.propDecidable _) (∑ ω,Wf x ω*((Next ω-1:ℕ):ℝ)) 0) ≤
        (1-p)*(if Past x then ∑ ω,Wf x ω*((Old x-1:ℕ):ℝ) else 0) := by
    by_cases hx : Past x
    · by_cases hg : Good x
      · simp only [hx,hg,and_self,ite_true,← Finset.sum_mul]
        rw [mul_comm (∑ ω, Wf x ω), ← mul_assoc]
        exact hFiber x hx hg
      · have h₀ : 0 ≤ ∑ ω,Wf x ω*((Old x-1:ℕ):ℝ) := Finset.sum_nonneg (fun ω _ =>
          mul_nonneg (by unfold Wf; split <;> simp_all [hW ω]) (by positivity))
        simpa only [hx,hg,not_false_eq_true,and_false,ite_false,ite_true] using
          mul_nonneg (sub_nonneg.mpr hp) h₀
    · simp [hx]
  have hPart (T : X → Prop) (Y : X → (E → Bool) → ℝ) :
      (∑ x, if T x then ∑ ω,Wf x ω*Y x ω else 0) =
      ∑ ω, if T (profile ω) then W ω*Y (profile ω) ω else 0 := by
    have he (x : X) : (if T x then ∑ ω,Wf x ω*Y x ω else 0) =
        ∑ ω, if T x then Wf x ω*Y x ω else 0 := by
      by_cases hx : T x <;> simp [hx]
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.sum_eq_single (profile ω)]
    · simp [Wf]
    · intro b _ hb
      simp [Wf,Ne.symm hb]
    · simp
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun x _ => hEvery x)
  rw [← Finset.mul_sum,hPart (fun x => Past x ∧ Good x) (fun _ ω => (Next ω-1:ℕ)),
    hPart Past (fun x _ => (Old x-1:ℕ))] at h
  apply le_trans _ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hw : Past (profile ω) ∧ Good (profile ω) <;> simp [hw,W]

end TFIMCKG
