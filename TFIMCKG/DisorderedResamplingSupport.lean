module
public import TFIMCKG.DisorderedResamplingReadout
/-! Observable support bookkeeping for a real centre-column resampling.
New dependence appears only in the bad branch and only on the outer
collar; padded and repeated labels may be kept as dummies. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {V X : Type*} [DecidableEq V]

def disorderedSupported (S : Finset V) (f : (V→X)→ℝ) : Prop :=
  ∀ u v, (∀ x∈S,u x=v x) → f u=f v

def disorderedRestrict (S : Finset V) (u : V→X) : S→X := fun x=>u x.1

theorem disorderedRestrict_eq {S : Finset V} {u v : V→X} (h : ∀ x∈S,u x=v x) :
    disorderedRestrict S u=disorderedRestrict S v :=
  funext (fun x=>h x.1 x.2)

theorem disorderedSupport_monotone {S T : Finset V} {f : (V→X)→ℝ}
    (h : S⊆T) (hf : disorderedSupported S f) : disorderedSupported T f :=
  fun u v huv=>hf u v (fun x hx=>huv x (h hx))

theorem disorderedSupport_empty_const {f : (V→X)→ℝ} (hf : disorderedSupported ∅ f)
    (u v : V→X) : f u=f v :=
  hf u v (fun x hx=>(Finset.notMem_empty x hx).elim)

theorem disorderedResample_supported [Fintype X] (T D : Finset V)
    (Q : (T→X)→(D→X)→X→ℝ) (hQ : ∀ a b,disorderedFiniteLaw (Q a b))
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hQcmp : ∀ a b c (G : X→ℝ), (∀ x,|G x|≤1) →
      |disorderedLawMean (Q a b) G - disorderedLawMean (Q a c) G|≤p)
    (f : (T→X)→X→ℝ) (hf : ∀ a x,|f a x|≤1) (ref : D→X) :
    ∃ (f₀ f₁ : (V→X)→ℝ),
      disorderedSupported T f₀ ∧ disorderedSupported (T∪D) f₁ ∧
      (∀ u,|f₀ u|≤1) ∧ (∀ u,|f₁ u|≤1) ∧
      ∀ u,disorderedResampleReadout Q f (disorderedRestrict T u) (disorderedRestrict D u)=
        (1-p)*f₀ u+p*f₁ u := by
  obtain ⟨f₀,f₁,h₀,h₁,hEq⟩ := disorderedResampleReadout_branch Q hQ p hp hp1 hQcmp f hf ref
  refine ⟨fun u=>f₀ (disorderedRestrict T u),fun u=>f₁ (disorderedRestrict T u) (disorderedRestrict D u),
    ?_,?_,fun _=>h₀ _,fun _=>h₁ _ _,fun _=>hEq _ _⟩
  · intro u v h
    exact congrArg f₀ (disorderedRestrict_eq h)
  · intro u v h
    exact congrArg₂ f₁
      (disorderedRestrict_eq (fun x hx=>h x (Finset.mem_union_left D hx)))
      (disorderedRestrict_eq (fun x hx=>h x (Finset.mem_union_right T hx)))

theorem disorderedSupported_pending_step {A B D : Finset V} {x : V}
    {f₀ f₁ : (V→X)→ℝ} (T : Finset V)
    (hT : T⊆(A.erase x)∪B)
    (h₀ : disorderedSupported T f₀)
    (h₁ : disorderedSupported (T∪D) f₁) :
    disorderedSupported (A.erase x∪B) f₀ ∧
    disorderedSupported (A.erase x∪(B∪D)) f₁ := by
  refine ⟨disorderedSupport_monotone hT h₀,disorderedSupport_monotone ?_ h₁⟩
  intro y hy
  have hy' := Finset.mem_union.mp hy
  rcases hy' with hy'|hy'
  · rcases Finset.mem_union.mp (hT hy') with hl|hr
    · exact Finset.mem_union_left _ hl
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hr)
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ hy')

end TFIMCKG
