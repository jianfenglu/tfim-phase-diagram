module
public import TFIMCKG.DisorderedRosterGuardCore
/-! Assemble the local response contract for the runtime roster from
the common normalized Gibbs kernel and its comparison on exterior
collar paths. The source identification is stated as an exact
readout identity, not a supplied contraction. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V X : Type*} [DecidableEq V] [Fintype X]

def disorderedFillLocalTest (T : Finset V) (x : V) (baseline : V→X)
    (q : T→X) (a : X) (z : V) : X :=
  if z=x then a else if hz : z∈T then q ⟨z,hz⟩ else baseline z

omit [Fintype X] in
theorem disorderedLocal_test_factor (S : Finset V) (x : V) (baseline : V→X)
    (f : (V→X)→ℝ) (hf : disorderedSupported S f) (u : V→X) :
    f (disorderedFillLocalTest (S.erase x) x baseline (disorderedRestrict (S.erase x) u) (u x))=f u := by
  apply hf
  intro y hy
  by_cases hx : y=x
  · subst y
    simp [disorderedFillLocalTest]
  · have hMem : y∈S.erase x := Finset.mem_erase.mpr ⟨hx,hy⟩
    simp [disorderedFillLocalTest,hx,hMem,disorderedRestrict]

def DisorderedCommonLocalKernels (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V)
    (baseline : V→X) (p : ℝ) : Prop :=
  ∀ (S : Finset V) (x : V), x∈S →
    let T := S.erase x
    ∃ (Q : (T→X)→(D x→X)→X→ℝ),
      (∀ q d,disorderedFiniteLaw (Q q d)) ∧
      (∀ q d e (H : X→ℝ),(∀ a,|H a|≤1) →
        |disorderedLawMean (Q q d) H-disorderedLawMean (Q q e) H|≤p) ∧
      ∀ f : (V→X)→ℝ,disorderedSupported S f →
        Λ f=Λ (fun u=>disorderedResampleReadout Q
          (fun q a=>f (disorderedFillLocalTest T x baseline q a))
          (disorderedRestrict T u) (disorderedRestrict (D x) u))

theorem disorderedLocalResponse_of_commonKernels (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ)
    (D : V→Finset V) (baseline : V→X) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hKernel : DisorderedCommonLocalKernels Λ D baseline p) :
    DisorderedLocalResponse Λ D p := by
  intro S x hx f hn hs
  let T := S.erase x
  obtain ⟨Q,hQ,hCmp,hID⟩ := hKernel S x hx
  obtain ⟨f₀,f₁,h₀,h₁,h0n,h1n,hMix⟩ := disorderedResample_supported T (D x) Q hQ p hp hp1 hCmp
    (fun q a=>f (disorderedFillLocalTest T x baseline q a))
    (fun q a=>hn _) (disorderedRestrict (D x) baseline)
  refine ⟨f₀,f₁,h0n,h1n,h₀,h₁,?_⟩
  rw [hID f hs]
  have hFun : (fun u=>disorderedResampleReadout Q
      (fun q a=>f (disorderedFillLocalTest T x baseline q a))
      (disorderedRestrict T u) (disorderedRestrict (D x) u))=(1-p) • f₀+p • f₁ := funext hMix
  rw [hFun,map_add,map_smul,map_smul]
  rfl

def DisorderedGuardedCommonLocalKernels (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V)
    (baseline : V→X) (p : ℝ) (allowed : V→Prop) : Prop :=
  ∀ (S : Finset V) (x : V), allowed x → x∈S →
    let T := S.erase x
    ∃ (Q : (T→X)→(D x→X)→X→ℝ),
      (∀ q d,disorderedFiniteLaw (Q q d)) ∧
      (∀ q d e (H : X→ℝ),(∀ a,|H a|≤1) →
        |disorderedLawMean (Q q d) H-disorderedLawMean (Q q e) H|≤p) ∧
      ∀ f : (V→X)→ℝ,disorderedSupported S f →
        Λ f=Λ (fun u=>disorderedResampleReadout Q
          (fun q a=>f (disorderedFillLocalTest T x baseline q a))
          (disorderedRestrict T u) (disorderedRestrict (D x) u))

theorem disorderedGuardedLocalResponse_of_commonKernels (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ)
    (D : V→Finset V) (baseline : V→X) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (allowed : V→Prop) (hKernel : DisorderedGuardedCommonLocalKernels Λ D baseline p allowed) :
    DisorderedGuardedLocalResponse Λ D p allowed := by
  intro S x ha hx f hn hs
  let T := S.erase x
  obtain ⟨Q,hQ,hCmp,hID⟩ := hKernel S x ha hx
  obtain ⟨f₀,f₁,h₀,h₁,h0n,h1n,hMix⟩ := disorderedResample_supported T (D x) Q hQ p hp hp1 hCmp
    (fun q a=>f (disorderedFillLocalTest T x baseline q a))
    (fun q a=>hn _) (disorderedRestrict (D x) baseline)
  refine ⟨f₀,f₁,h0n,h1n,h₀,h₁,?_⟩
  rw [hID f hs]
  have hFun : (fun u=>disorderedResampleReadout Q
      (fun q a=>f (disorderedFillLocalTest T x baseline q a))
      (disorderedRestrict T u) (disorderedRestrict (D x) u))=(1-p) • f₀+p • f₁ := funext hMix
  rw [hFun,map_add,map_smul,map_smul]
  rfl

end TFIMCKG
