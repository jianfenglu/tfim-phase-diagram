module

public import TFIMCKG.NewResults.Mask.Compatible
import TFIMCKG.NewResults.Currents.Parts

/-!
# Physical walks and a binary twist

Appendix J.8.1, pp. 134–135, L5283. A walk in a multigraph keeps
the edge labels, including loops and parallel bonds. Its bit is the
parity of its traversals of the prescribed cut in either direction.
A twist fails to have a consistent spin labeling exactly when there
is a closed walk of odd parity.
-/

public section
namespace TFIMCKG

variable {V E : Type}

/-- Walk on the occupied edges of U with parity measured by p.
Concatenation joins equal vertices, including the time coordinate on a mesh. -/
inductive SignedWalk (s d : E → V) (p U : E → Bool) : V → V → Bool → Prop
  | bond (e : E) (he : U e = true) : SignedWalk s d p U (s e) (d e) (p e)
  | nil (x : V) : SignedWalk s d p U x x false
  | rev {x y a} (h : SignedWalk s d p U x y a) : SignedWalk s d p U y x a
  | append {x y z a b} (h : SignedWalk s d p U x y a) (k : SignedWalk s d p U y z b) :
      SignedWalk s d p U x z (a ^^ b)

variable {s d : E → V} {p U : E → Bool} {x y : V} {b : Bool}

theorem SignedWalk.connected (h : SignedWalk s d p U x y b) :
    fkIntrinsicConnected s d U x y := by
  induction h with
  | bond e he => exact .rel _ _ ⟨e,he,rfl,rfl⟩
  | nil => exact .refl _
  | rev _ ih => exact .symm _ _ ih
  | append _ _ ih ij => exact .trans _ _ _ ih ij

theorem exists_signedWalk_iff_connected (p : E → Bool) :
    (∃ b, SignedWalk s d p U x y b) ↔ fkIntrinsicConnected s d U x y := by
  refine ⟨fun ⟨_,h⟩ => h.connected, fun h => ?_⟩
  induction h with
  | rel _ _ he =>
    obtain ⟨e,he,rfl,rfl⟩ := he
    exact ⟨_,.bond e he⟩
  | refl => exact ⟨_,.nil _⟩
  | symm _ _ _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,h.rev⟩
  | trans _ _ _ _ _ ih ij =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ij
    exact ⟨_,h.append k⟩

/-- An odd walk has both endpoints in every region containing all open edges. -/
theorem SignedWalk.endpoints (h : SignedWalk s d p U x y b)
    {R : V → Prop} (hr : ∀ e, U e = true → R (s e) ∧ R (d e)) :
    (x = y ∧ b = false) ∨ (R x ∧ R y) := by
  induction h with
  | bond e he => exact Or.inr (hr e he)
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | rev _ ih => exact ih.imp (fun h => ⟨h.1.symm,h.2⟩) And.symm
  | append _ _ ih ij =>
    rcases ih with ⟨rfl,rfl⟩ | ⟨hx,hy⟩
    · simpa only [Bool.false_xor] using ij
    rcases ij with ⟨rfl,_⟩ | ⟨_,hz⟩
    · exact Or.inr ⟨hx,hy⟩
    exact Or.inr ⟨hx,hz⟩

/-- Map only occupied bonds. Each can reverse orientation independently. -/
theorem SignedWalk.map {W F : Type} {s' d' : F → W} {p' U' : F → Bool}
    (h : SignedWalk s d p U x y b) (f : V → W) (g : E → F)
    (hg : ∀ e, U e = true → U' (g e) = true ∧ p e = p' (g e) ∧
      ((s' (g e) = f (s e) ∧ d' (g e) = f (d e)) ∨
       (s' (g e) = f (d e) ∧ d' (g e) = f (s e)))) :
    SignedWalk s' d' p' U' (f x) (f y) b := by
  induction h with
  | bond e he =>
    obtain ⟨hu,hp,ht⟩ := hg e he
    rw [hp]
    rcases ht with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · rw [← hs,← hd]
      exact .bond _ hu
    rw [← hs,← hd]
    exact .rev (.bond _ hu)
  | nil => exact .nil _
  | rev _ ih => exact ih.rev
  | append _ _ ih ij => exact ih.append ij

theorem SignedWalk.mono {U' : E → Bool} (h : SignedWalk s d p U x y b) (hu : U ≤ U') :
    SignedWalk s d p U' x y b :=
  h.map id id fun e he => ⟨Bool.le_iff_imp.mp (hu e) he,rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem SignedWalk.color_eq (h : SignedWalk s d p U x y b) {c : SpinConfig V}
    (hc : fkTwistCompatible s d p U c) : c x = (c y ^^ b) := by
  induction h with
  | bond e he => exact hc e he
  | nil => exact (Bool.xor_false _).symm
  | rev _ ih => rw [ih,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  | @append _ _ _ a b _ _ ih ij => rw [ih,ij,Bool.xor_assoc,Bool.xor_comm b a]

/-- Choose a root in each component and a walk to each vertex. If the
resulting bits violate a bond constraint, the two root walks and the
violating bond make an odd closed walk. No finiteness assumption is needed. -/
theorem not_exists_fkTwistCompatible_iff_odd_walk (s d : E → V) (p U : E → Bool) :
    (¬ ∃ c, fkTwistCompatible s d p U c) ↔ ∃ x, SignedWalk s d p U x x true := by
  constructor
  · intro hn
    let root (v : V) := (oddPart s d U v).out
    have paths (v : V) : ∃ a, SignedWalk s d p U (root v) v a :=
      (exists_signedWalk_iff_connected p).mpr (Quotient.exact (Quotient.out_eq (oddPart s d U v)))
    choose c hc using paths
    have bad : ¬ fkTwistCompatible s d p U c := fun h => hn ⟨c,h⟩
    unfold fkTwistCompatible at bad
    push Not at bad
    obtain ⟨e,he,hne⟩ := bad
    have hs := hc (s e)
    have hr : root (s e) = root (d e) := congrArg Quotient.out (oddPart_edge s d U he)
    rw [hr] at hs
    have loop := (hs.append (.bond e he)).append (hc (d e)).rev
    have ht : ((c (s e) ^^ p e) ^^ c (d e)) = true :=
      (show ∀ a b t : Bool, a ≠ (b ^^ t) → ((a ^^ t) ^^ b) = true by decide) _ _ _ hne
    rw [ht] at loop
    exact ⟨_,loop⟩
  rintro ⟨x,h⟩ ⟨c,hc⟩
  exact (show ∀ a : Bool, a ≠ (a ^^ true) by decide) _ (h.color_eq hc)

end TFIMCKG
