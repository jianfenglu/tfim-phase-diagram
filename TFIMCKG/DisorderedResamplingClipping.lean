module
public import TFIMCKG.DisorderedPathBridgeLikelihood
/-! The exact two-branch decomposition used after one local positive
resampling. The branch probability is deterministic, not a random
boundary-dependent coupling weight. -/
@[expose] public noncomputable section
namespace TFIMCKG

def disorderedResamplingCenter (p r : ℝ) : ℝ := max (-1+p) (min (1-p) r)

theorem disorderedResamplingCenter_bounds (p r : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    |disorderedResamplingCenter p r|≤1-p := by
  apply abs_le.mpr
  unfold disorderedResamplingCenter
  constructor
  · have h : -(1-p)=-1+p := by ring
    rw [h]; exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem disorderedResamplingCenter_error (p r q : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (hq : |q|≤1) (hosc : |q-r|≤p) :
    |q-disorderedResamplingCenter p r|≤p := by
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp hq
  obtain ⟨ho₁,ho₂⟩ := abs_le.mp hosc
  unfold disorderedResamplingCenter
  by_cases hr₁ : r≤-1+p
  · rw [min_eq_right (by linarith),max_eq_left hr₁]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · by_cases hr₂ : r≤1-p
    · rw [min_eq_right hr₂,max_eq_right (le_of_not_ge hr₁)]
      exact hosc
    · rw [min_eq_left (le_of_not_ge hr₂),max_eq_right (by linarith)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem disorderedResampling_clipped_exact {A B : Type*}
    (f : A→B→ℝ) (r : A→ℝ) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hf : ∀ a b, |f a b|≤1)
    (hosc : ∀ a b, |f a b-r a|≤p) :
    ∃ (f₀ : A→ℝ) (f₁ : A→B→ℝ),
      (∀ a, |f₀ a|≤1) ∧ (∀ a b, |f₁ a b|≤1) ∧
      (∀ a b, f a b=(1-p)*f₀ a+p*f₁ a b) := by
  let C (a : A) := disorderedResamplingCenter p (r a)
  refine ⟨fun a=>C a/(1-p),fun a b=>(f a b-C a)/p,?_⟩
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [abs_div,abs_of_pos (by linarith : 0<1-p),div_le_one (by linarith : 0<1-p)]
    exact disorderedResamplingCenter_bounds p (r a) hp.le hp1.le
  · intro a b
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact disorderedResamplingCenter_error p (r a) (f a b) hp.le hp1.le (hf a b) (hosc a b)
  · intro a b
    field_simp [show 1-p≠0 by linarith,hp.ne']
    ring

end TFIMCKG
