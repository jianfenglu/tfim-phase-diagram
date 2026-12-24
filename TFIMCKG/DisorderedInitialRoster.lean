module
public import TFIMCKG.DisorderedGuardedStoppedSweep
public import TFIMCKG.DisorderedBreadthFirstOrder
/-! Start the actual exploration from any prescribed finite support.
The roots enumerate exactly that support; all deeper slots start
empty, and the breadth-first scheduler is chosen independently of coins. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {V X : Type*} [DecidableEq V]

def disorderedRootLabels (S : Finset V) (b n : ℕ) :
    DisorderedMaterialAddress b n S.card→Option V :=
  fun a=>if a.2.1.val=0 then some ((S.equivFin).symm a.1).val else none

theorem disorderedRootLabels_support (S : Finset V) (b n : ℕ) :
    disorderedMaterialSupport (disorderedRootLabels S b n)=S := by
  ext v
  rw [disorderedmem_materialSupport]
  constructor
  · rintro ⟨a,h⟩
    unfold disorderedRootLabels at h
    split at h
    · rw [←Option.some.inj h]
      exact ((S.equivFin).symm a.1).2
    · contradiction
  · intro hv
    let i := S.equivFin ⟨v,hv⟩
    let root : DisorderedMaterialAddress b n S.card := (i,⟨0,fun j=>Fin.elim0 j⟩)
    exact ⟨root,by simp [disorderedRootLabels,root,i]⟩

def disorderedRootRoster (S : Finset V) (b n : ℕ)
    (f : (V→X)→ℝ) (hF : ∀ u,|f u|≤1) (hs : disorderedSupported S f) :
    DisorderedRosterState (DisorderedMaterialAddress b n S.card) V X :=
  ⟨disorderedRootLabels S b n,f,hF,by rw [disorderedRootLabels_support];exact hs⟩

theorem disorderedRootRoster_initial (S : Finset V) (b n : ℕ) (r₀ : ℕ)
    (d : V→ℕ) (hD : ∀ x∈S,d x≤r₀)
    (f : (V→X)→ℝ) (hF : ∀ u,|f u|≤1) (hs : disorderedSupported S f) :
    ∀ a x,(disorderedRootRoster S b n f hF hs).labels a=some x→
      a.2.1.val=0 ∧ d x≤r₀ := by
  intro a x h
  have hx : x∈S := by
    rw [←disorderedRootLabels_support S b n,disorderedmem_materialSupport]
    exact ⟨a,h⟩
  refine ⟨?_,hD x hx⟩
  change disorderedRootLabels S b n a=some x at h
  unfold disorderedRootLabels at h
  split at h
  · assumption
  · contradiction

end TFIMCKG
