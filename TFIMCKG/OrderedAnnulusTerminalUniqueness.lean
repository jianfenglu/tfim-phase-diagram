module
public import TFIMCKG.OrderedAnnulusActiveLabels

/-! A terminal frontier with at most one active class forces every
two intrinsic outer-to-inner arms to join, via actual exposed paths. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {E V : Type*} [Fintype V]

theorem orderedAnnulus_singleActive_joins (s d : E → V) (R : V → Prop) (a : E → Bool)
    (Source FrontOld : V → Prop)
    (hS : ∀ x, Source x → R x)
    (hCross : ∀ e u v, a e=true → R u → ¬R v →
      ((s e=u ∧ d e=v) ∨ (d e=u ∧ s e=v)) → FrontOld u)
    (hCard : (orderedAnnulusActiveLabels s d (orderedAnnulusRegionMask s d R a) Source FrontOld).card ≤ 1)
    {x₀ x₁ y₀ y₁ : V} (hx₀ : Source x₀) (hy₀ : Source y₀)
    (hx₁ : ¬R x₁) (hy₁ : ¬R y₁)
    (hx : fkIntrinsicConnected s d a x₀ x₁) (hy : fkIntrinsicConnected s d a y₀ y₁) :
    fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R a) x₀ y₀ := by
  let w := orderedAnnulusRegionMask s d R a
  let Q := fkClusterSetoid s d w
  let S := orderedAnnulusActiveLabels s d w Source FrontOld
  have hMem (x y : V) (hX : Source x) (hY : ¬R y) (h : fkIntrinsicConnected s d a x y) :
      Quotient.mk Q x ∈ S := by
    obtain ⟨e,u,v,he,hu,hv,hI,hP⟩ := orderedFKIntrinsic_first_crossing s d R a (hS x hX) hY h
    exact (orderedAnnulusActiveLabels_mem s d w Source FrontOld _).mpr
      ⟨x,u,hX,hCross e u v he hu hv hI,hP,rfl⟩
  have h := (Finset.card_le_one.mp hCard) (Quotient.mk Q x₀) (hMem x₀ x₁ hx₀ hx₁ hx)
    (Quotient.mk Q y₀) (hMem y₀ y₁ hy₀ hy₁ hy)
  exact Quotient.exact h

end TFIMCKG
