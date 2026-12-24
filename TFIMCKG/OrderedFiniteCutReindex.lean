module
public import TFIMCKG.OrderedBornCountedWaveBand

/-! The board-edge reindex uses only monotonicity of event mass.
All finite wave enumerations remain opaque at the combinatorial join. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

theorem orderedCut_reindex_eventually
    {I E Ω : Type*} [Fintype I]
    (e : I↪E) (IConf : I→Finset I) (EConf : E→Finset E)
    (Allowed : E→Prop) (Closed : E→Ω→Prop) (TypedClosed : I→Ω→Prop)
    (weight : ℕ→(Ω→Prop)→ℝ) (p : ℝ) (hp : 0≤p)
    (hWmono : ∀ M P Q,(∀ z,P z→Q z)→weight M P≤weight M Q)
    (hWzero : ∀ M,weight M (fun _=>False)=0)
    (hE : ∀ a,Allowed a→a∈Set.range e)
    (hConf : ∀ i k,k∈IConf i→e k∈EConf (e i))
    (hClosed : ∀ i z,Allowed (e i)→Closed (e i) z→TypedClosed i z)
    (hTyped : ∀ T : Finset I,(∀ i∈T,∀ j∈T,i≠j→j∉IConf i)→
      ∀ᶠ M : ℕ in atTop,weight M (fun z=>∀ i∈T,TypedClosed i z)≤p^T.card)
    (S : Finset E) (hS : ∀ i∈S,∀ j∈S,i≠j→j∉EConf i) :
    ∀ᶠ M : ℕ in atTop,weight M (fun z=>∀ a∈S,Allowed a ∧ Closed a z)≤p^S.card := by
  by_cases hAll : ∀ a∈S,Allowed a
  · let T := Finset.univ.filter fun i : I=>e i∈S
    have hMap : T.map e=S := by
      ext a
      rw [Finset.mem_map]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact (Finset.mem_filter.mp hi).2
      · intro ha
        obtain ⟨i,hi⟩ := hE a (hAll a ha)
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ ha⟩,hi⟩
    have hCard : T.card=S.card := by rw [←hMap,Finset.card_map]
    have hTS : ∀ i∈T,∀ j∈T,i≠j→j∉IConf i := by
      intro i hi j hj hij h
      exact hS (e i) (Finset.mem_filter.mp hi).2 (e j) (Finset.mem_filter.mp hj).2
        (fun he=>hij (e.injective he)) (hConf i j h)
    have hSub (z : Ω) (hz : ∀ a∈S,Allowed a ∧ Closed a z) :
        ∀ i∈T,TypedClosed i z := by
      intro i hi
      have h := hz (e i) (Finset.mem_filter.mp hi).2
      exact hClosed i z h.1 h.2
    filter_upwards [hTyped T hTS] with M hM
    rw [←hCard]
    exact (hWmono M _ _ hSub).trans hM
  · push Not at hAll
    obtain ⟨a,ha,hA⟩ := hAll
    apply Filter.Eventually.of_forall
    intro M
    refine (hWmono M _ (fun _=>False) (fun z hz=>hA (hz a ha).1)).trans ?_
    rw [hWzero M]
    exact pow_nonneg hp _

end TFIMCKG
