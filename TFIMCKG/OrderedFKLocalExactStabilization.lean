module
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-! Exact local stabilization of nested physical point configurations.
In an open-ordered coupling, the bridge set grows and the death set shrinks.
We use actual finite sets of times, not convergence of their locations. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter

theorem orderedFK_marksets_increasing_eventually_eq {α : Type*}
    (A : ℕ → Set α) (hmono : Monotone A) (U : Set α)
    (hU : U.Finite) (hCover : ∀ x ∈ U, ∃ n, x ∈ A n)
    (hSub : ∀ n, A n ⊆ U) :
    ∀ᶠ n in atTop, A n = U := by
  classical
  let s := hU.toFinset
  let stage (x : α) : ℕ :=
    if h : x ∈ U then Classical.choose (hCover x h) else 0
  apply eventually_atTop.2
  refine ⟨s.sup stage, fun n hn => (hSub n).antisymm ?_⟩
  intro x hx
  have hx' : x ∈ s := hU.mem_toFinset.mpr hx
  have hstage : x ∈ A (stage x) := by
    simpa only [stage, dite_eq_left hx] using Classical.choose_spec (hCover x hx)
  exact hmono ((Finset.le_sup (f := stage) hx').trans hn) hstage

theorem orderedFK_marksets_decreasing_eventually_eq {α : Type*}
    (A : ℕ → Set α) (hanti : Antitone A) (U : Set α)
    (hA : (A 0).Finite) (hKeep : ∀ n, U ⊆ A n)
    (hRemove : ∀ x ∈ A 0, x ∉ U → ∃ n, x ∉ A n) :
    ∀ᶠ n in atTop, A n = U := by
  classical
  let D (n : ℕ) := A 0 \ A n
  have hmono : Monotone D := by
    intro i j hij x hx
    exact ⟨hx.1, fun h => hx.2 (hanti hij h)⟩
  have hfin : (A 0 \ U).Finite := hA.subset (fun _ h => h.1)
  have hCover : ∀ x ∈ A 0 \ U, ∃ n, x ∈ D n := by
    intro x hx
    obtain ⟨n, hn⟩ := hRemove x hx.1 hx.2
    exact ⟨n, hx.1, hn⟩
  have hSub : ∀ n, D n ⊆ A 0 \ U :=
    fun n _ hx => ⟨hx.1, fun h => hx.2 (hKeep n h)⟩
  filter_upwards [orderedFK_marksets_increasing_eventually_eq D hmono _ hfin hCover hSub]
    with n hn
  exact Set.Subset.antisymm (fun x hx => by
    by_contra h
    have h' : x ∈ A 0 \ U := ⟨hanti (Nat.zero_le n) hx, h⟩
    rw [← hn] at h'
    exact h'.2 hx) (hKeep n)

theorem orderedFK_local_marksets_eventually_eq {ι α : Type*} (S : Finset ι)
    (B D : ι → ℕ → Set α) (Binf Dinf : ι → Set α)
    (hB : ∀ i ∈ S, ∀ᶠ n in atTop, B i n = Binf i)
    (hD : ∀ i ∈ S, ∀ᶠ n in atTop, D i n = Dinf i) :
    ∀ᶠ n in atTop, ∀ i ∈ S, B i n = Binf i ∧ D i n = Dinf i := by
  classical
  have h : ∀ i : S, ∀ᶠ n in atTop, B i n = Binf i ∧ D i n = Dinf i :=
    fun i => (hB i i.property).and (hD i i.property)
  have e := eventually_all.mpr h
  exact e.mono (fun n hn i hi => hn ⟨i, hi⟩)

end TFIMCKG
