module
public import TFIMCKG.DisorderedCoinExecution
public import TFIMCKG.DisorderedResamplingSupport
/-! The observable difference can remain complex throughout stopping,
even for a real bounded test, so there is no hidden factor from taking
its real and imaginary parts in the intermediate bills. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem disorderedCoinExecute_complex_gap {S : Type*} (p : ℝ)
    (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool) (D : ℕ→S→ℂ)
    (hStep : ∀ t s,D t s=((1-p:ℝ):ℂ)*D (t+1) (next t s false)+(p:ℂ)*D (t+1) (next t s true))
    (n t : ℕ) (s : S) :
    D t s=∑ w : Fin n→Bool,(disorderedLinearTapeWeight p w:ℂ) *
      D (disorderedExecuteStop next stop n t s w).1 (disorderedExecuteStop next stop n t s w).2 := by
  have hR (t s) : (D t s).re =
      (1-p)*(D (t+1) (next t s false)).re+p*(D (t+1) (next t s true)).re := by
    simpa [Complex.mul_re] using congrArg Complex.re (hStep t s)
  have hI (t s) : (D t s).im =
      (1-p)*(D (t+1) (next t s false)).im+p*(D (t+1) (next t s true)).im := by
    simpa [Complex.mul_im] using congrArg Complex.im (hStep t s)
  apply Complex.ext
  · simpa [Complex.re_sum,Complex.mul_re] using
      (disorderedStoppedMean_exact p next stop (fun t s=>(D t s).re) hR n t s).symm.trans
        (disorderedStoppedMean_eq_tape p next stop (fun t s=>(D t s).re) n t s)
  · simpa [Complex.im_sum,Complex.mul_im] using
      (disorderedStoppedMean_exact p next stop (fun t s=>(D t s).im) hI n t s).symm.trans
        (disorderedStoppedMean_eq_tape p next stop (fun t s=>(D t s).im) n t s)

theorem disorderedResample_complex_gap {A B X : Type*} [Fintype X]
    (Λ : (A→B→ℝ) →ₗ[ℝ] ℂ) (Q : A→B→X→ℝ)
    (hQ : ∀ a b,disorderedFiniteLaw (Q a b)) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hQcmp : ∀ a b c (G : X→ℝ), (∀ x,|G x|≤1) →
      |disorderedLawMean (Q a b) G - disorderedLawMean (Q a c) G|≤p)
    (f : A→X→ℝ) (hf : ∀ a x,|f a x|≤1) (b₀ : B) :
    ∃ (f₀ : A→ℝ) (f₁ : A→B→ℝ),
      (∀ a,|f₀ a|≤1) ∧ (∀ a b,|f₁ a b|≤1) ∧
      Λ (disorderedResampleReadout Q f) =
        ((1-p:ℝ):ℂ)*Λ (fun a _=>f₀ a)+(p:ℂ)*Λ f₁ := by
  obtain ⟨f₀,f₁,h₀,h₁,h⟩ := disorderedResampleReadout_branch Q hQ p hp hp1 hQcmp f hf b₀
  refine ⟨f₀,f₁,h₀,h₁,?_⟩
  have he : disorderedResampleReadout Q f = (1-p) • (fun (a:A) (_:B)=>f₀ a) + p • f₁ :=
    funext (fun a=>funext (h a))
  rw [he,map_add,map_smul,map_smul]
  rfl
end TFIMCKG
