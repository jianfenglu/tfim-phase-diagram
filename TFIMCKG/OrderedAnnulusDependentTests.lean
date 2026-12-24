module
public import TFIMCKG.OrderedAnnulusPinnedStopping

/-! Per-profile test indices can be the actual cluster quotient,
which changes with the exposure. Tagging proves that their exact
count and realized-success count survive the common test space. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

def orderedAnnulusTaggedEvent {X Y Ω : Type*} (tag : X ↪ Y)
    (B : X → Ω → Prop) (y : Y) (ω : Ω) : Prop :=
  ∃ x, tag x=y ∧ B x ω

def orderedAnnulusTaggedSupport {X Y E : Type*} (tag : X ↪ Y)
    (T : Finset X) (S : X → Finset E) (y : Y) : Finset E :=
  (T.filter (fun x => tag x=y)).biUnion S

theorem orderedAnnulusTaggedEvent_apply {X Y Ω : Type*} (tag : X ↪ Y)
    (B : X → Ω → Prop) (x : X) (ω : Ω) :
    orderedAnnulusTaggedEvent tag B (tag x) ω ↔ B x ω := by
  constructor
  · rintro ⟨z,h,he⟩
    exact (tag.injective h) ▸ he
  · exact fun h => ⟨x,rfl,h⟩

theorem orderedAnnulusTaggedSupport_apply {X Y E : Type*}
    (tag : X ↪ Y) (T : Finset X) (S : X → Finset E) (x : X) (hx : x∈T) :
    orderedAnnulusTaggedSupport tag T S (tag x) = S x := by
  ext e
  unfold orderedAnnulusTaggedSupport
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_biUnion.mp h
    have hEq : z=x := tag.injective (Finset.mem_filter.mp hz).2
    exact hEq ▸ he
  · intro h
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩,h⟩

theorem orderedAnnulusTaggedSuccess_count {X Y Ω : Type*} (tag : X ↪ Y)
    (T : Finset X) (B : X → Ω → Prop) (ω : Ω) :
    ((T.map tag).filter (fun y => orderedAnnulusTaggedEvent tag B y ω)).card =
    (T.filter (fun x => B x ω)).card := by
  have h : (T.map tag).filter (fun y => orderedAnnulusTaggedEvent tag B y ω) =
      (T.filter (fun x => B x ω)).map tag := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy,hB⟩ := Finset.mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,
        (orderedAnnulusTaggedEvent_apply tag B x ω).mp hB⟩,rfl⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨hx,hB⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x,hx,rfl⟩,
        (orderedAnnulusTaggedEvent_apply tag B x ω).mpr hB⟩
  rw [h,Finset.card_map]

def orderedAnnulusProfileTag (X : ℕ → Type*) (I : (i : ℕ) → X i → Type*)
    (i : ℕ) (x : X i) : I i x ↪ (Σ j : ℕ, Σ y : X j, I j y) where
  toFun k := ⟨i,x,k⟩
  inj' := by intro a b h; cases h; rfl

theorem orderedAnnulus_profile_iteration_dependent {E V : Type*} [Fintype E] [Fintype V]
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (X : ℕ → Type*) [∀ j, Fintype (X j)]
    (profile : (j : ℕ) → (E → Bool) → X j)
    (pre : ∀ i j : ℕ, i < j → X j → X i)
    (hpre : ∀ i j : ℕ, ∀ h : i < j, ∀ a, pre i j h (profile j a) = profile i a)
    (Old : (j : ℕ) → X j → ℕ) (Good : (j : ℕ) → X j → Prop)
    (I : (j : ℕ) → X j → Type*)
    (T : (j : ℕ) → (x : X j) → Finset (I j x))
    (B : (j : ℕ) → (x : X j) → I j x → (E → Bool) → Prop)
    (S : (j : ℕ) → (x : X j) → I j x → Finset E)
    (A : (E → Bool) → Prop)
    (p : ℝ) (hp : p ≤ 1)
    (hT : ∀ j x, Good j x → (T j x).card = Old j x-1)
    (hUnread : ∀ j x, Good j x → ∀ i ∈ T j x, ∀ e ∈ S j x i,
      orderedFKDoesNotRead (fun ω => profile j ω=x) e ∧ orderedFKDoesNotRead A e)
    (hTrial : ∀ j x, Good j x → ∀ i ∈ T j x,
      orderedFKUniformTrial s d J (S j x i) (B j x i) p)
    (hDrop : ∀ j x, Good j x → ∀ ω, A ω → profile j ω=x →
      Old (j+1) (profile (j+1) ω) ≤ Old j x-((T j x).filter (fun i => B j x i ω)).card)
    (N : ℕ) :
    orderedFKEventMass s d J (fun ω => A ω ∧ 2≤Old N (profile N ω)) ≤
      (∑ j ∈ Finset.range N, orderedFKEventMass s d J (fun ω => A ω ∧ ¬Good j (profile j ω))) +
        (1-p)^N*(∑ ω, if A ω then fkFreeBondMarginal s d J ω*((Old 0 (profile 0 ω)-1:ℕ):ℝ) else 0) := by
  let f := orderedAnnulusProfileTag X I
  let T' j x := (T j x).map (f j x)
  let B' j x := orderedAnnulusTaggedEvent (f j x) (B j x)
  let S' j x := orderedAnnulusTaggedSupport (f j x) (T j x) (S j x)
  apply orderedAnnulus_profile_iteration_context s d J hJ X profile pre hpre Old Good T' B' S' A p hp
  · intro j x hx
    simpa [T'] using hT j x hx
  · intro j x hx t ht e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ht
    have hS := orderedAnnulusTaggedSupport_apply (f j x) (T j x) (S j x) i hi
    exact hUnread j x hx i hi e (hS ▸ he)
  · intro j x hx t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ht
    change orderedFKUniformTrial s d J (orderedAnnulusTaggedSupport (f j x) (T j x) (S j x) (f j x i))
      (orderedAnnulusTaggedEvent (f j x) (B j x) (f j x i)) p
    rw [orderedAnnulusTaggedSupport_apply (f j x) (T j x) (S j x) i hi]
    convert hTrial j x hx i hi using 1
    funext ω
    exact propext (orderedAnnulusTaggedEvent_apply (f j x) (B j x) i ω)
  · intro j x hg a ha hx
    change _ ≤ _-(((T j x).map (f j x)).filter (fun y => orderedAnnulusTaggedEvent (f j x) (B j x) y a)).card
    rw [orderedAnnulusTaggedSuccess_count]
    exact hDrop j x hg a ha hx

end TFIMCKG
