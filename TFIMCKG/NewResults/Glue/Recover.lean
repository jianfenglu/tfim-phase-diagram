module

public import TFIMCKG.NewResults.Glue.Repair
public import TFIMCKG.NewResults.Glue.Contact

/-!
# Recovering a modified site from one orientation

Appendix J.7.2–3, L5238–5250. The crossing is chosen in the smaller
domain. First contact is tested in the larger domain. Its location
depends only on the output configuration, orientation and marks.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Glue
open scoped Classical

variable {E V R : Type} (s d : E → V) (π : V → R) (rank : V → ℕ)
  (U U' : E → Bool) (φ : R → Bool) (A X Y C : Set V) (z : R)

/-- A crossing in U reached from A in U'. -/
def Joined : Prop :=
  ∃ x ∈ X, To s d U Set.univ x Y ∧ reachesPort s d A U' x

/-- The output identifies z by every possible first contact. -/
def Identifies : Prop :=
  ∃ C, Crossing s d π rank U φ Y X C ∧
    (∃ v, firstTouch s d π U' A C v) ∧ ∀ v, firstTouch s d π U' A C v → v = z

/-- A usable first entrance. The smaller domain can omit the entering
edge. Even in this case the predecessor must not be reachable from X. -/
structure Arrival (j : E) (a : V) : Prop where
  touch : ∃ v ∈ C, π v = z
  terminal : ∀ x ∈ X, π x ≠ z
  misses : ¬ reachesPort s d X U a
  branch : ∃ p ∈ A, Via s d U' {v | π v ≠ z} p a
  enters : leads s d π U' z j a

variable {s d π rank U U' φ A X Y C z} {W W' : E → Bool} {a x : V}
  {j : E} {z' : R} {L G : Set E} {b : Bool}

theorem Joined.flip (h : Joined s d U U' A X Y) (hle : U ≤ U') :
    Joined s d U U' A Y X := by
  obtain ⟨x,hx,⟨y,hy,hc⟩,ha⟩ := h
  exact ⟨y,hy,⟨x,hx,hc.symm⟩,ha.pre (fkIntrinsicConnected_mono hle hc.symm.connected)⟩

theorem Identifies.unique (hr : Function.Injective rank)
    (h : Identifies s d π rank U U' φ A X Y z)
    (h' : Identifies s d π rank U U' φ A X Y z') : z = z' := by
  obtain ⟨C,hC,⟨v,hv⟩,hz⟩ := h
  obtain ⟨D,hD,_,hz'⟩ := h'
  obtain rfl := hC.unique hr hD
  exact (hz v hv).symm.trans (hz' v hv)

variable [DecidableEq R]

theorem Crossing.repair [Fintype V] (hc : Crossing s d π rank U φ Y X C)
    (hY : Rods π Y) (hle : U ≤ U') (hf : ¬ Joined s d U U' A X Y)
    (ht : Arrival s d π U U' A X C z j a)
    (hL : ∀ e ∈ L, leads s d π U z e a) :
    ∃ (G : Set E) (b : Bool), Good s d π U z G ∧ L ⊆ G ∧
      ∀ W W', Patch s d π U W z G → Patch s d π U' W' z (insert j G) →
        Identifies s d π rank W W' (Function.update φ z b) A X Y z := by
  obtain ⟨x,hx,hr⟩ := hc
  have hm : ∀ x ∈ X, ¬ fkIntrinsicConnected s d U x a :=
    fun x hx h => ht.misses ⟨x,hx,.symm _ _ h⟩
  obtain ⟨G,b,hG,hl,hr'⟩ := hr.repair hY hL (ht.terminal x hx.1.1)
    (fun _ _ => Set.mem_univ _) (hm x hx.1.1) ht.touch
  refine ⟨G,b,hG,hl,fun W W' h h' => ?_⟩
  obtain ⟨hret,C',hC,hz,hold⟩ := hr' W h
  have hc' : Crossing s d π rank W (Function.update φ z b) Y X C' := by
    refine ⟨x,hx.restrict ⟨hx.1.1,hC.path.mono hC.inside⟩ ?_,hC⟩
    rintro y ⟨hy,ht'⟩
    exact ⟨hy,h.restore (fun e u _ => hret e u) (ht.terminal y hy) (hm y hy) ht'⟩
  refine ⟨C',hc',exists_firstTouch π ?_,fun v hv => firstTouch_eq hv hz ?_⟩
  · obtain ⟨p,hp,ha⟩ := ht.branch
    obtain ⟨han,q,hq,hj⟩ := ht.enters
    have hp' := (h'.off (D := {v | π v ≠ z}) (fun _ h => h)).mp ha
    exact ⟨p,hp,q,hz q hq,.trans _ _ _ hp'.connected
      (h'.retain han hq hj (Set.mem_insert ..)).connected⟩
  intro p hp y hy hy' hp'
  have hp₀ := (h'.off (D := {v | π v ≠ z}) (fun _ h => h)).mpr hp'
  exact hf ⟨x,hx.1.1,hx.1.2,p,hp,.trans _ _ _
    (fkIntrinsicConnected_mono hle (hold y hy hy')) hp₀.symm.connected⟩

end TFIMCKG.Glue
