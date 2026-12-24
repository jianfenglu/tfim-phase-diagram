module
public import TFIMCKG.DisorderedDependencyLabels
/-! Actual material dependency roster for a breadth-first exploration.
A node's real label is erased, and its successful branch adds only the
padded collar slots. Duplicate sites and absent labels are harmless. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {A V X : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]

def disorderedMaterialSupport (L : A→Option V) : Finset V :=
  Finset.univ.biUnion (fun a=>match L a with | none=>∅ | some v=>{v})

theorem disorderedmem_materialSupport (L : A→Option V) (v : V) :
    v∈disorderedMaterialSupport L ↔ ∃ a,L a=some v := by
  unfold disorderedMaterialSupport
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
  apply exists_congr
  intro a
  cases h : L a <;> simp [h,eq_comm]

def disorderedRosterErase (L : A→Option V) (a : A) : A→Option V :=
  Function.update L a none

def disorderedRosterBurst (L : A→Option V) (a : A) {b : ℕ} (e : Fin b↪A)
    (D : Finset V) (k : A) : Option V :=
  if h : ∃ i,e i=k then disorderedPadLabels D b h.choose
  else disorderedRosterErase L a k

theorem disorderedRosterErase_support (L : A→Option V) (a : A) (x : V) (hx : L a=some x) :
    (disorderedMaterialSupport L).erase x⊆disorderedMaterialSupport (disorderedRosterErase L a) := by
  intro u hu
  obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
  obtain ⟨i,hi⟩ := (disorderedmem_materialSupport L u).mp hu
  have ha : i≠a := by intro h; subst i; exact hne (Option.some.inj (hi.symm.trans hx))
  exact (disorderedmem_materialSupport _ _).mpr ⟨i, by simp [disorderedRosterErase,Function.update_of_ne ha,hi]⟩

theorem disorderedRosterBurst_collar (L : A→Option V) (a : A) {b : ℕ} (e : Fin b↪A)
    (D : Finset V) (hD : D.card≤b) : D⊆disorderedMaterialSupport (disorderedRosterBurst L a e D) := by
  intro v hv
  obtain ⟨i,hi⟩ := (disorderedPadLabels_range D b hD v).2 hv
  apply (disorderedmem_materialSupport _ _).2
  refine ⟨e i,?_⟩
  unfold disorderedRosterBurst
  have h : ∃ j,e j=e i := ⟨i,rfl⟩
  rw [dite_eq_left h,show h.choose=i from e.injective h.choose_spec,hi]

theorem disorderedRosterBurst_retained (L : A→Option V) (a : A) {b : ℕ} (e : Fin b↪A)
    (D : Finset V) (hFresh : ∀ i,L (e i)=none) :
    disorderedMaterialSupport (disorderedRosterErase L a)⊆disorderedMaterialSupport (disorderedRosterBurst L a e D) := by
  intro v hv
  obtain ⟨j,hj⟩ := (disorderedmem_materialSupport _ _).1 hv
  have h : ¬∃ i,e i=j := by
    rintro ⟨i,hi⟩
    subst j
    by_cases hE : e i=a <;> simp [disorderedRosterErase,Function.update_of_ne,hE,hFresh] at hj
  exact (disorderedmem_materialSupport _ _).2 ⟨j, by simp [disorderedRosterBurst,h,hj]⟩

theorem disorderedRosterStep_support (L : A→Option V) (a : A) (x : V) (hx : L a=some x)
    {b : ℕ} (e : Fin b↪A) (D : Finset V) (hD : D.card≤b) (hFresh : ∀ i,L (e i)=none)
    (f₀ f₁ : (V→X)→ℝ)
    (h₀ : disorderedSupported ((disorderedMaterialSupport L).erase x) f₀)
    (h₁ : disorderedSupported ((disorderedMaterialSupport L).erase x∪D) f₁) :
    disorderedSupported (disorderedMaterialSupport (disorderedRosterErase L a)) f₀ ∧
      disorderedSupported (disorderedMaterialSupport (disorderedRosterBurst L a e D)) f₁ := by
  let ht := disorderedRosterErase_support L a x hx
  refine ⟨disorderedSupport_monotone ht h₀,disorderedSupport_monotone ?_ h₁⟩
  intro v hv
  rcases Finset.mem_union.mp hv with hv|hv
  · exact disorderedRosterBurst_retained L a e D hFresh (ht hv)
  · exact disorderedRosterBurst_collar L a e D hD hv

end TFIMCKG
