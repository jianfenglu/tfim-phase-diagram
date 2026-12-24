module

public import TFIMCKG.NewResults.Wire.Escape
public import TFIMCKG.NewResults.Target.Reach

/-!
# Wiring merges two arms when there is no third arm

Appendix J.9.3, L5387. Work in a finite window. A path from an
unchanged component to a first exit remains unchanged. Hence a
second exiting component after the surgery would have been a third
one beforehand.
-/

public section
namespace TFIMCKG.Wire
open Glue
open scoped Classical

variable {V E : Type} {s d : E → V} {U W : E → Bool}
  {D H X : Set V} {x y : V}

theorem Agree.to_iff (ha : Agree s d U W D) :
    To s d U H x D ↔ To s d W H x D := by
  suffices ∀ P Q, Agree s d P Q D → To s d P H x D → To s d Q H x D from
    ⟨this U W ha,this W U ha.symm⟩
  rintro P Q he ⟨y,hy,hv⟩
  by_cases hx : x ∈ D
  · exact ⟨x,hx,.refl hv.left⟩
  obtain ⟨e,a,b,h₁,h₂,h₃,h₄⟩ := hv.first (H := Dᶜ) hx (not_not.mpr hy)
  have hwa : Via s d Q H x a := (he.via (H := H) h₁).mono Set.sdiff_subset
  have hw := he.step h₂.symm h₁.right.2
  exact ⟨b,not_not.mp h₄,hwa.trans (hw.symm.via hwa.right h₃)⟩

theorem Agree.retain (ha : Agree s d U W D) (hn : ¬ To s d U H x D)
    (hv : Via s d U H x y) : Via s d W H x y := by
  refine ⟨hv.left,hv.right,fkIntrinsicConnected_retain hv.path ?_⟩
  intro e he hc
  obtain ⟨hu,hb⟩ := Bool.and_eq_true_iff.mp he
  have hne : s e ∉ D := fun h => hn ⟨_,h,hv.left,(of_decide_eq_true hb).1,hc⟩
  exact Bool.and_eq_true_iff.mpr ⟨(ha e (Or.inl hne)).symm.trans hu,hb⟩

theorem Agree.retain_escape (ha : Agree s d U W D) (hd : D ⊆ H)
    (hx : x ∈ H) (hn : ¬ To s d U H x D) (he : Escapes s d U H x) :
    Escapes s d W H x := by
  obtain ⟨e,a,b,hv,hs,hb⟩ := he.first hx
  exact ⟨b,hb,.trans _ _ _ (ha.retain hn hv).connected
    (ha.step hs (fun h => hb (hd h))).connected⟩

theorem Solid.connect (hs : Solid s d U D) (hd : D ⊆ H)
    (hx : To s d U H x D) (hy : To s d U H y D) : Via s d U H x y := by
  obtain ⟨a,ha,hxa⟩ := hx
  obtain ⟨b,hb,hyb⟩ := hy
  exact (hxa.trans ((hs a ha b hb).mono hd)).trans hyb.symm

theorem Several.third (h : Several s d U D H 2) (hx : x ∈ X)
    (he : Escapes s d U H x) (hn : ¬ To s d U H x D) (hd : D ⊆ X) :
    Several s d U X H 3 := by
  obtain ⟨a,ha,hp⟩ := h
  refine ⟨Fin.cons x a,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hx,he⟩
    | succ i => exact ⟨hd (ha i).1,(ha i).2⟩
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => exact fun hv => hn ⟨a j,(ha j).1,hv⟩
  | succ i =>
    cases j using Fin.cases with
    | zero => exact fun hv => hn ⟨a i,(ha i).1,hv.symm⟩
    | succ j => exact hp (show i ≠ j from fun he => hij (congrArg Fin.succ he))

theorem merge (ha : Agree s d U W D) (hs : Solid s d W D)
    (hd : D ⊆ X) (hx : X ⊆ H)
    (h : Several s d U D H 2) (hn : ¬ Several s d U X H 3) :
    ¬ Several s d W X H 2 := by
  rintro ⟨a,he,hp⟩
  have ht (i) : To s d W H (a i) D := by
    by_contra hno
    have hne := ha.symm.retain_escape (hd.trans hx) (hx (he i).1) hno (he i).2
    exact hn (h.third (he i).1 hne (fun hh => hno (ha.to_iff.mp hh)) hd)
  exact hp (show (0 : Fin 2) ≠ 1 by decide) (hs.connect (hd.trans hx) (ht 0) (ht 1))

end TFIMCKG.Wire
