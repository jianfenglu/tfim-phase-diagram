module
public import TFIMCKG.CriticalSimonParity
/-! Exact two-colour switching lemma on a finite multigraph, prior to
the high-temperature expansion. The switching flow and cut edge are
chosen from the xor graph alone, which makes switching injective. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {V E : Type*} [Fintype V] [Fintype E]

def simonInner {V E : Type*} (s d : E → V) (A : Set V) (e : E) : V :=
  if s e ∈ A then s e else d e

def simonOuter {V E : Type*} (s d : E → V) (A : Set V) (e : E) : V :=
  if s e ∈ A then d e else s e

def simonCrossing {V E : Type*} (s d : E → V) (A : Set V) (e : E) : Prop :=
  simonInner s d A e ∈ A ∧ simonOuter s d A e ∉ A

theorem simonPair_reorient {V E : Type*} (s d : E → V) (A : Set V) (e : E) :
    simonPair (simonInner s d A e) (simonOuter s d A e) = simonPair (s e) (d e) := by
  by_cases h : s e ∈ A
  · simp [simonInner,simonOuter,h]
  · simp [simonInner,simonOuter,h,simonPair,add_comm]

structure SimonEscape (s d : E → V) (A : Set V) (f : E → SimonBit) (x : V) where
  edge : E
  route : E → SimonBit
  crossing : simonCrossing s d A edge
  active : f edge = 1
  source : simonFlow s d route = simonPair x (simonInner s d A edge)
  support : ∀ e, route e = 0 ∨ (s e ∈ A ∧ d e ∈ A ∧ f e = 1)

theorem simonEscape_exists (s d : E → V) (A : Set V) (f : E → SimonBit) (x y : V)
    (hx : x ∈ A) (hy : y ∉ A) (hf : simonFlow s d f = simonPair x y) :
    Nonempty (SimonEscape s d A f x) := by
  obtain ⟨e,a,b,he,ha,hb,hab,hc⟩ := simonInteriorCut_exists s d A f x y hx hy hf
  have hi : simonInner s d A e = a := by
    rcases hab with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [simonInner,h₁,h₂,ha,hb]
  have ho : simonOuter s d A e = b := by
    rcases hab with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [simonOuter,h₁,h₂,ha,hb]
  rw [← hi] at hc
  obtain ⟨p,hp,hps⟩ := simonConnected_interior_flow s d A f hc
  exact ⟨⟨e,p,by unfold simonCrossing; rw [hi,ho]; exact ⟨ha,hb⟩,he,hp,hps⟩⟩

def simonEscapeChosen (s d : E → V) (A : Set V) (x y : V) (hx : x ∈ A) (hy : y ∉ A)
    (f : E → SimonBit) (hf : simonFlow s d f = simonPair x y) :
    SimonEscape s d A f x := Classical.choice (simonEscape_exists s d A f x y hx hy hf)

def simonInteriorSupport {V E : Type*} (s d : E → V) (A : Set V) (f : E → SimonBit) : Prop :=
  ∀ e, f e = 0 ∨ (s e ∈ A ∧ d e ∈ A)

abbrev SimonSwitchInput (s d : E → V) (A : Set V) (x y : V) :=
  {t : (E → SimonBit) × (E → SimonBit) //
    simonFlow s d t.1 = simonPair x y ∧ simonFlow s d t.2 = 0 ∧ simonInteriorSupport s d A t.2}

abbrev SimonSwitchOutput (s d : E → V) (A : Set V) (x y : V) :=
  {t : E × (E → SimonBit) × (E → SimonBit) //
    simonCrossing s d A t.1 ∧
    simonFlow s d t.2.1 = simonPair (simonOuter s d A t.1) y ∧
    simonFlow s d t.2.2 = simonPair x (simonInner s d A t.1) ∧
    simonInteriorSupport s d A t.2.2}

def simonInputEscape (s d : E → V) (A : Set V) {x y : V} (hx : x∈A) (hy : y∉A)
    (p : SimonSwitchInput s d A x y) : SimonEscape s d A (p.val.1+p.val.2) x :=
  simonEscapeChosen s d A x y hx hy _ (by rw [simonFlow_add,p.property.1,p.property.2.1,add_zero])

omit [Fintype V] [Fintype E] in
theorem simonInteriorSupport_add (s d : E → V) (A : Set V) {f q : E → SimonBit}
    (hf : simonInteriorSupport s d A f) (hq : simonInteriorSupport s d A q) :
    simonInteriorSupport s d A (f+q) := by
  intro e
  rcases hf e with h₁|h₁
  · rcases hq e with h₂|h₂
    · exact Or.inl (by change f e + q e = 0; rw [h₁,h₂,add_zero])
    · exact Or.inr h₂
  · exact Or.inr h₁

def simonSwitch (s d : E → V) (A : Set V) {x y : V} (hx : x∈A) (hy : y∉A)
    (p : SimonSwitchInput s d A x y) : SimonSwitchOutput s d A x y := by
  let q := simonInputEscape s d A hx hy p
  refine ⟨(q.edge, (p.val.1+q.route+simonDelta q.edge), (p.val.2+q.route)), ?_⟩
  refine ⟨q.crossing,?_,?_,?_⟩
  · change simonFlow s d (p.val.1+q.route+simonDelta q.edge) = _
    rw [simonFlow_add,simonFlow_add,p.property.1,q.source,simonFlow_delta,←simonPair_reorient s d A q.edge]
    funext v
    change (simonDelta x v + simonDelta y v) +
      (simonDelta x v + simonDelta (simonInner s d A q.edge) v) +
      (simonDelta (simonInner s d A q.edge) v + simonDelta (simonOuter s d A q.edge) v) =
      simonDelta (simonOuter s d A q.edge) v + simonDelta y v
    calc
      _ = (simonDelta x v+simonDelta x v) +
            (simonDelta (simonInner s d A q.edge) v+simonDelta (simonInner s d A q.edge) v) +
            (simonDelta (simonOuter s d A q.edge) v+simonDelta y v) := by ac_rfl
      _ = _ := by simp only [simonBit_add_self,add_zero,zero_add]
  · change simonFlow s d (p.val.2+q.route) = _
    rw [simonFlow_add,p.property.2.1,q.source,zero_add]
  · exact simonInteriorSupport_add s d A p.property.2.2 (fun e =>
      (q.support e).imp id (fun h => ⟨h.1,h.2.1⟩))

theorem simonSwitch_recovers_xor (s d : E → V) (A : Set V) {x y : V} (hx : x∈A) (hy : y∉A)
    (p : SimonSwitchInput s d A x y) :
    (simonSwitch s d A hx hy p).val.2.1 +
      (simonSwitch s d A hx hy p).val.2.2 + simonDelta (simonSwitch s d A hx hy p).val.1 =
      p.val.1 + p.val.2 := by
  let q := simonInputEscape s d A hx hy p
  funext e
  change p.val.1 e+q.route e+simonDelta q.edge e+(p.val.2 e+q.route e)+simonDelta q.edge e =
    p.val.1 e+p.val.2 e
  calc
    _ = (q.route e+q.route e)+(simonDelta q.edge e+simonDelta q.edge e)+(p.val.1 e+p.val.2 e) := by ac_rfl
    _ = _ := by simp only [simonBit_add_self,add_zero,zero_add]

private theorem simonEscapeChosen_route_congr (s d : E → V) (A : Set V) {x y : V}
    (hx : x∈A) (hy : y∉A) {f f' : E → SimonBit} (e : f=f')
    (hf : simonFlow s d f = simonPair x y) (hf' : simonFlow s d f' = simonPair x y) :
    (simonEscapeChosen s d A x y hx hy f hf).route =
      (simonEscapeChosen s d A x y hx hy f' hf').route := by
  subst f'
  rfl

theorem simonSwitch_injective (s d : E → V) (A : Set V) {x y : V} (hx : x∈A) (hy : y∉A) :
    Function.Injective (simonSwitch s d A hx hy) := by
  intro p r he
  have hxor : p.val.1+p.val.2 = r.val.1+r.val.2 := by
    rw [← simonSwitch_recovers_xor s d A hx hy p, he, simonSwitch_recovers_xor]
  let q := simonInputEscape s d A hx hy p
  let q' := simonInputEscape s d A hx hy r
  have hpref : q.route = q'.route := by
    unfold q q' simonInputEscape
    exact simonEscapeChosen_route_congr s d A hx hy hxor _ _
  have hedge : q.edge = q'.edge := congrArg (fun z => z.val.1) he
  apply Subtype.ext
  apply Prod.ext
  · have h := congrArg (fun z => z.val.2.1) he
    change p.val.1+q.route+simonDelta q.edge = r.val.1+q'.route+simonDelta q'.edge at h
    rw [hpref,hedge] at h
    exact add_right_cancel (add_right_cancel h)
  · have h := congrArg (fun z => z.val.2.2) he
    change p.val.2+q.route = r.val.2+q'.route at h
    rw [hpref] at h
    exact add_right_cancel h

end TFIMCKG
