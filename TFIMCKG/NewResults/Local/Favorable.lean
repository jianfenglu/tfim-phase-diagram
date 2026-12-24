module

public import TFIMCKG.NewResults.Local.Trials
public import TFIMCKG.NewResults.Local.Confined
public import TFIMCKG.NewResults.Local.Section

/-!
# A favorable shell or an exit

Appendix J.9.4, p. 141, L5402–5407. Conditional on a fixed exterior,
confinement without an odd cycle in the shell can use just one total
bit. A free donor ratio therefore controls the cost of this joint event.
-/

public section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (s d : E → V) {J : E → ℝ} {ρ : ℝ}

theorem cycleMass_favorable (hJ : 0 ≤ J) (D : Set E) (S : Set V) (p : E → Bool)
    (hρ : signedRatio s d (fun e => if e ∈ D then J e else 0) p ≤ 1-2*ρ)
    (A : (E → Bool) → Prop) (hA : ∀ Q R, (∀ e, e ∉ D → R e = Q e) → A Q → A R) :
    ρ * orderedMeasuredEventMass (cycleMass s d J) A ≤
      orderedMeasuredEventMass (cycleMass s d J)
        (fun Q => A Q ∧ (donorConfined s d D S Q → shellOdd s d S p Q)) := by
  let F (Q : E → Bool) (e : ↥(Dᶜ)) := Q e
  let μ := cycleMass s d J
  let G (Q : E → Bool) := donorConfined s d D S Q → shellOdd s d S p Q
  have he {Q R} (h : F Q = F R) (e : E) (he : e ∉ D) : R e = Q e :=
    (congrFun h ⟨e,he⟩).symm
  have h₀ : 0 ≤ signedRatio s d (fun e => if e ∈ D then J e else 0) p :=
    (Real.exp_pos _).le
  have hc (Q : E → Bool) (hq : μ Q ≠ 0) : binaryIncidence s d (binaryBit ∘ Q) = 0 := by
    by_contra h
    exact hq (by simp [μ,cycleMass,h])
  have h₁ (i : ↥(Dᶜ) → Bool) (b : SimonBit) :
      orderedMeasuredEventMass μ (fun Q => F Q = i ∧ seamCharge Q p = b) ≤
        (1-ρ) * orderedMeasuredEventMass μ (fun Q => F Q = i) := by
    let R (e : E) := if h : e ∈ D then false else i ⟨e,h⟩
    have hf (Q) : F Q = i ↔ ∀ e, e ∉ D → Q e = R e := by
      constructor
      · intro ht e he
        simpa [R,he,F] using congrFun ht ⟨e,he⟩
      · intro ht
        funext e
        simpa [F,R,show e.val ∉ D from e.property] using ht e.val e.property
    simp_rw [hf]
    exact (cycleMass_bias_bound s d hJ D p R b).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hρ])
        (orderedMeasuredEventMass_nonneg _ (cycleMass_nonneg _ _ _ hJ) _))
  have h₂ : orderedMeasuredEventMass μ (fun Q => A Q ∧ ¬G Q) ≤
      (1-ρ) * orderedMeasuredEventMass μ A := by
    refine orderedMeasuredEventMass_fiber_bound (cycleMass_nonneg _ _ _ hJ)
      (by linarith only [h₀,hρ]) F (fun Q => seamCharge Q p) h₁
      (fun Q R h => hA Q R (he h)) ?_
    intro Q R h hm hm' hq hr
    obtain ⟨ht,hn⟩ := not_imp.mp hq
    exact ht.charge_eq (he h) (hc Q hm) (hc R hm') hn (not_imp.mp hr).2
  change ρ * orderedMeasuredEventMass μ A ≤ orderedMeasuredEventMass μ (fun Q => A Q ∧ G Q)
  linarith only [h₂,orderedMeasuredEventMass_split μ A G]

end TFIMCKG
