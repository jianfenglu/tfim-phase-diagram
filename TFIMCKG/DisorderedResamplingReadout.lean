module
public import TFIMCKG.DisorderedResamplingClipping
public import TFIMCKG.DisorderedPinnedGridInfluence
public import Mathlib.Algebra.Module.LinearMap.Defs
/-! One genuine resampling of the centre path against its boundary
kernel. The exact clipping preserves the stopped observable comparison;
its good branch forgets all new collar coordinates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {A B X : Type*} [Fintype X]

def disorderedResampleReadout (Q : A→B→X→ℝ) (f : A→X→ℝ) (a : A) (b : B) : ℝ :=
  disorderedLawMean (Q a b) (f a)

theorem disorderedResampleReadout_abs (Q : A→B→X→ℝ) (hQ : ∀ a b,disorderedFiniteLaw (Q a b))
    (f : A→X→ℝ) (hf : ∀ a x,|f a x|≤1) (a : A) (b : B) :
    |disorderedResampleReadout Q f a b|≤1 := by
  unfold disorderedResampleReadout disorderedLawMean
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [←(hQ a b).2]
  apply Finset.sum_le_sum
  intro x _
  rw [abs_mul,abs_of_nonneg ((hQ a b).1 x)]
  exact (mul_le_mul_of_nonneg_left (hf a x) ((hQ a b).1 x)).trans_eq (mul_one _)

theorem disorderedResampleReadout_branch (Q : A→B→X→ℝ)
    (hQ : ∀ a b,disorderedFiniteLaw (Q a b)) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hQcmp : ∀ a b c (G : X→ℝ), (∀ x,|G x|≤1) →
      |disorderedLawMean (Q a b) G - disorderedLawMean (Q a c) G|≤p)
    (f : A→X→ℝ) (hf : ∀ a x,|f a x|≤1) (b₀ : B) :
    ∃ (f₀ : A→ℝ) (f₁ : A→B→ℝ),
      (∀ a,|f₀ a|≤1) ∧ (∀ a b,|f₁ a b|≤1) ∧
      (∀ a b,disorderedResampleReadout Q f a b=(1-p)*f₀ a+p*f₁ a b) := by
  apply disorderedResampling_clipped_exact (disorderedResampleReadout Q f)
    (fun a=>disorderedResampleReadout Q f a b₀) p hp hp1
    (disorderedResampleReadout_abs Q hQ f hf)
  intro a b
  exact hQcmp a b b₀ (f a) (hf a)

theorem disorderedResampleReadout_gap (ν μ : (A→B→ℝ) →ₗ[ℝ] ℝ)
    (Q : A→B→X→ℝ) (hQ : ∀ a b,disorderedFiniteLaw (Q a b))
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hQcmp : ∀ a b c (G : X→ℝ), (∀ x,|G x|≤1) →
      |disorderedLawMean (Q a b) G - disorderedLawMean (Q a c) G|≤p)
    (f : A→X→ℝ) (hf : ∀ a x,|f a x|≤1) (b₀ : B) :
    ∃ (f₀ : A→ℝ) (f₁ : A→B→ℝ),
      (∀ a,|f₀ a|≤1) ∧ (∀ a b,|f₁ a b|≤1) ∧
      (ν-μ) (disorderedResampleReadout Q f) =
        (1-p)*(ν-μ) (fun a _=>f₀ a)+p*(ν-μ) f₁ := by
  obtain ⟨f₀,f₁,h₀,h₁,h⟩ := disorderedResampleReadout_branch Q hQ p hp hp1 hQcmp f hf b₀
  refine ⟨f₀,f₁,h₀,h₁,?_⟩
  have he : disorderedResampleReadout Q f =
      (1-p) • (fun (a:A) (_:B)=>f₀ a) + p • f₁ := funext (fun a=>funext (h a))
  rw [he,map_add,map_smul,map_smul]
  rfl

end TFIMCKG
