module
public import TFIMCKG.DisorderedRosterStageSupport
public import TFIMCKG.DisorderedStoppingGeometry
/-! Propagate the spatial displacement attached to the concrete
birth depth of each real label, including duplicates. Every actual
resampling ball and every terminal test remains in the safe region. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {A V X : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]

def disorderedRosterLabelRelation (R : A→V→Prop) (w : A→Option V) : Prop :=
  ∀ a x,w a=some x → R a x

theorem disorderedRosterScanner_labelRelation
    (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (R : A→V→Prop)
    (hChild : ∀ t a e,schedule t=some (a,e) →
      ∀ x y,R a x → y∈D x → ∀ j,R (e j) y)
    (t : ℕ) (s : DisorderedRosterState A V X)
    (hS : disorderedRosterLabelRelation R s.labels) (coin : Bool) :
    disorderedRosterLabelRelation R (disorderedRosterScanner Λ D p hLocal hD schedule t s coin).labels := by
  cases hsc : schedule t with
  | none => simpa only [disorderedRosterScanner_noneSchedule Λ D p hLocal hD schedule t s hsc coin] using hS
  | some z =>
    obtain ⟨a,e⟩ := z
    cases hx : s.labels a with
    | none => simpa only [disorderedRosterScanner_noLabel Λ D p hLocal hD schedule t s a e hsc hx coin] using hS
    | some x =>
      by_cases hFresh : ∀ j,s.labels (e j)=none
      · let z := disorderedRosterTwoBranch Λ D p hLocal hD a e s x hx hFresh
        have hErase : disorderedRosterLabelRelation R (disorderedRosterErase s.labels a) := by
          intro j y hy
          by_cases hEq : j=a
          · simp [disorderedRosterErase,hEq] at hy
          · exact hS j y (by simpa [disorderedRosterErase,Function.update_of_ne hEq] using hy)
        cases coin
        · have hh : disorderedRosterLabelRelation R z.val.1.labels := by rw [z.2.1];exact hErase
          simpa only [disorderedRosterScanner_someLabel Λ D p hLocal hD schedule t s a e hsc x hx,dite_eq_left hFresh,Bool.false_eq_true,ite_false] using hh
        · have hh : disorderedRosterLabelRelation R z.val.2.labels := by
            rw [z.2.2.1]
            intro k y hy
            by_cases he : ∃ j,e j=k
            · have hPad : disorderedPadLabels (D x) b he.choose=some y := by
                simpa only [disorderedRosterBurst,dite_eq_left he] using hy
              have hY : y∈D x := (disorderedPadLabels_range (D x) b (hD x) y).1 ⟨he.choose,hPad⟩
              exact he.choose_spec ▸ hChild t a e hsc x y (hS a x hx) hY he.choose
            · exact hErase k y (by simpa [disorderedRosterBurst,he] using hy)
          simpa only [disorderedRosterScanner_someLabel Λ D p hLocal hD schedule t s a e hsc x hx,dite_eq_left hFresh,ite_true] using hh
      · simpa only [disorderedRosterScanner_someLabel Λ D p hLocal hD schedule t s a e hsc x hx,dite_eq_right hFresh] using hS

omit [Fintype A] [DecidableEq A] in
theorem disorderedMaterial_depthRadius_safe {b n k : ℕ} (L r r₀ : ℕ)
    (d : V→V→ℕ) (a₀ : V) (W : Finset V) (hW : ∀ y,d a₀ y≤r/3→y∈W)
    (hR : 12*r₀≤r) (hn : n=r/(4*(L+1)))
    (s : DisorderedRosterState (DisorderedMaterialAddress b n k) V X)
    (hS : disorderedRosterLabelRelation (fun a x=>d a₀ x≤r₀+a.2.1.val*(L+1)) s.labels) :
    disorderedSupported W s.test := by
  apply disorderedSupport_monotone _ s.supported
  intro y hy
  obtain ⟨a,ha⟩ := (disorderedmem_materialSupport _ _).1 hy
  apply hW
  have hA : a.2.1.val≤n := Nat.le_of_lt_succ a.2.1.isLt
  have hh := Nat.add_le_add_left (Nat.mul_le_mul_right (L+1) hA) r₀
  exact (hS a y ha).trans (hh.trans (by simpa [hn] using disorderedStoppingRadius_budget r r₀ L hR))

end TFIMCKG
