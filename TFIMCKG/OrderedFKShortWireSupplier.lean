module
public import TFIMCKG.OrderedBlockShortArmCondition
public import TFIMCKG.OrderedDomainWireUniformBound

/-! The one admitted equilibrium seed is a positive centered
free-box arm in the finite reference mesh. Monotone wired
comparison supplies every finite exterior wiring without an
additional equilibrium assumption. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

universe u
variable {V E : Type u} [Fintype V] [Fintype E]

theorem orderedFK_shortWire_bound_of_free
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e) (rad : V→ℕ)
    (center : V) (r : ℕ) (δ : ℝ)
    (hFree : fkFreeAverage s d J (orderedFKShortArmMissing s d rad center r)≤δ) :
    OrderedUniformWireUpper s d J (orderedFKShortArmMissing s d rad center r) δ := by
  intro G _ S D K hK
  let s' := Sum.elim s S
  let d' := Sum.elim d D
  let J' := Sum.elim J K
  have hJ' : ∀ e : E⊕G,0≤J' e := by
    rintro (e|e)
    · exact hJ e
    · exact (hK e).le
  have hMass := orderedFKWireSliceAllOpen_pos s' d' J' hJ' hK
  exact (orderedFKIntrinsicSlice_decreasing_le_free s' d' J' hJ' (fun _=>true) hMass
    (orderedFKShortArmMissing s d rad center r) (orderedFKShortArmMissing_antitone s d rad center r)
    (by intro a; unfold orderedFKShortArmMissing; split <;> norm_num)).trans hFree

end TFIMCKG
