module

public import TFIMCKG.NewResults.Flags.Packed
public import TFIMCKG.NewResults.Contacts.Data

/-!
# Certifying even components after flag promotions

Appendix J.3.3–5, L5015–5042. A test assigns a bit to each listed
shape and must agree at each promoted rod shared by retained shapes.
Zero total for every such test persists under further mergers.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V R : Type} {visit : V → R → Prop} {T : Finset V} {ω η : R → Bool}
    {v u a : V} {c : V → Bool}

def RodLabels (visit : V → R → Prop) (T : Finset V) (ω : R → Bool) (c : V → Bool) :=
  ∀ v ∈ T, ∀ u ∈ T, ∀ r, visit v r → visit u r → ω r = true → c v = c u

def RodJoin (visit : V → R → Prop) (T : Finset V) (ω : R → Bool) (v u : V) :=
  ∀ c, RodLabels visit T ω c → c v = c u

def FlagsEven (visit : V → R → Prop) (T : Finset V) (ω : R → Bool) :=
  ∀ c, RodLabels visit T ω c → ∑ v ∈ T, binaryBit (c v) = 0

theorem RodLabels.weaken (hc : RodLabels visit T η c) (h : ω ≤ η) :
    RodLabels visit T ω c :=
  fun v hv u hu r h₁ h₂ hr => hc v hv u hu r h₁ h₂ (top_unique (hr ▸ h r : true ≤ η r))

theorem RodJoin.mono (v u : V) : Monotone (fun ω => RodJoin visit T ω v u) :=
  fun _ _ h hp c hc => hp c (hc.weaken h)

theorem FlagsEven.mono : Monotone (FlagsEven visit T) :=
  fun _ _ h hp c hc => hp c (hc.weaken h)

theorem RodJoin.refl (v : V) : RodJoin visit T ω v v := fun _ _ => rfl

theorem RodJoin.symm (hv : RodJoin visit T ω v u) : RodJoin visit T ω u v :=
  fun c hc => (hv c hc).symm

theorem RodJoin.trans (hv : RodJoin visit T ω v u) (hu : RodJoin visit T ω u a) :
    RodJoin visit T ω v a := fun c hc => (hv c hc).trans (hu c hc)

theorem sum_binaryBit_of_constant (h : Even T.card) (x : Bool)
    (hc : ∀ v ∈ T, c v = x) : ∑ v ∈ T, binaryBit (c v) = 0 := by
  rw [sum_congr rfl (g := fun _ => binaryBit x) (fun v hv => congrArg _ (hc v hv)),sum_const]
  obtain ⟨n,hn⟩ := h
  rw [hn,add_smul]
  have hz : ∀ a : ZMod 2, a+a=0 := by decide
  exact hz _

theorem flagsEven_of_root (h : Even T.card) (u : V)
    (hc : ∀ v ∈ T, RodJoin visit T ω v u) : FlagsEven visit T ω := by
  intro c h₁
  exact sum_binaryBit_of_constant h (c u) fun v hv => hc v hv c h₁

variable [Fintype V] {rod : V → V → R} {E H : V → V → Prop}
  {m : ℕ} {Δ : ℝ} {s : ℕ → ℝ} (D : ContactData m Δ s visit rod E H)

include D in
theorem ContactData.join (hv : v ∈ T) (hu : u ∈ T) (h : shareRod visit v u)
    (hr : ω (rod v u) = true) : RodJoin visit T ω v u :=
  fun _ hc => hc v hv u hu _ (D.chosen _ _ h).1 (D.chosen _ _ h).2 hr

end TFIMCKG
