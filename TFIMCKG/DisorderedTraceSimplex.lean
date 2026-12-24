module
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Convex.StdSimplex
/-! The multivariate tube version of the three-lines theorem over a
finite simplex. This is the analytic interpolation for trace products. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical
open Complex.HadamardThreeLines

def disorderedSimplexTubePoint {ι : Type*} (x y : ι→ℝ) : ι→ℂ :=
  fun i => (x i:ℂ)+(y i:ℂ)*Complex.I

theorem disorderedSimplexTube_three_lines {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι→ℂ)→ℂ)
    (hHol : ∀ (x y θ : ι→ℝ), Differentiable ℂ
      (fun z : ℂ => F (fun i=>(x i:ℂ)+z*(y i:ℂ)+(θ i:ℂ)*Complex.I)))
    (M : ℝ) (hBound : ∀ (x y : ι→ℝ), x∈stdSimplex ℝ ι →
      ‖F (disorderedSimplexTubePoint x y)‖≤M)
    (hV : ∀ i (y : ι→ℝ), ‖F (disorderedSimplexTubePoint (Pi.single i 1) y)‖≤1)
    (x y : ι→ℝ) (hx : x∈stdSimplex ℝ ι) :
    ‖F (disorderedSimplexTubePoint x y)‖≤1 := by
  let C : Set (ι→ℝ) := {x | x∈stdSimplex ℝ ι ∧
    ∀ y : ι→ℝ, ‖F (disorderedSimplexTubePoint x y)‖≤1}
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    have hx' : x∈stdSimplex ℝ ι ∧ ∀ y : ι→ℝ, ‖F (disorderedSimplexTubePoint x y)‖≤1 := hx
    have hy' : y∈stdSimplex ℝ ι ∧ ∀ y' : ι→ℝ, ‖F (disorderedSimplexTubePoint y y')‖≤1 := hy
    refine ⟨(convex_stdSimplex ℝ ι) hx'.1 hy'.1 ha hb hab,?_⟩
    intro θ
    let f (z : ℂ) := F (fun i=>(x i:ℂ)+z*((y i-x i:ℝ):ℂ)+(θ i:ℂ)*Complex.I)
    have hv (z : ℂ) :
        (fun i=>(x i:ℂ)+z*((y i-x i:ℝ):ℂ)+(θ i:ℂ)*Complex.I) =
        disorderedSimplexTubePoint ((1-z.re)•x+z.re•y) (fun i=>θ i+z.im*(y i-x i)) := by
      funext i
      apply Complex.ext <;>
        simp [disorderedSimplexTubePoint,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
          Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
    have hd : DiffContOnCl ℂ f (verticalStrip 0 1) := (hHol x (y-x) θ).diffContOnCl
    have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
      refine ⟨M,?_⟩
      rintro v ⟨z,hz,rfl⟩
      have hz' : 0≤z.re ∧ z.re≤1 := hz
      have hs : (1-z.re)•x+z.re•y∈stdSimplex ℝ ι :=
        (convex_stdSimplex ℝ ι) hx'.1 hy'.1 (by linarith [hz'.2]) hz'.1 (by ring)
      change ‖f z‖≤M
      unfold f
      rw [hv]
      exact hBound _ _ hs
    have ha' : ∀ z ∈ Complex.re ⁻¹' ({0}:Set ℝ), ‖f z‖≤1 := by
      intro z hz
      have hz' : z.re=0 := hz
      unfold f
      rw [hv,hz',sub_zero,one_smul,zero_smul,add_zero]
      exact hx'.2 _
    have hb' : ∀ z ∈ Complex.re ⁻¹' ({1}:Set ℝ), ‖f z‖≤1 := by
      intro z hz
      have hz' : z.re=1 := hz
      unfold f
      rw [hv,hz',sub_self,zero_smul,one_smul,zero_add]
      exact hy'.2 _
    have hz : (b:ℂ)∈verticalClosedStrip 0 1 := by
      change 0≤b ∧ b≤1
      exact ⟨hb,by linarith⟩
    have H := norm_le_interp_of_mem_verticalClosedStrip'
      (show (0:ℝ)<1 by norm_num) hz hd hB ha' hb'
    have H' : ‖f (b:ℂ)‖≤1 := by simpa only [Real.one_rpow,one_mul] using H
    unfold f at H'
    rw [hv,Complex.ofReal_re,Complex.ofReal_im,
      show 1-b=a by linarith] at H'
    simp only [zero_mul,add_zero] at H'
    exact H'
  have hSub : Set.range (fun i : ι=>Pi.single i (1:ℝ))⊆C := by
    rintro x ⟨i,rfl⟩
    exact ⟨single_mem_stdSimplex ℝ i,hV i⟩
  have H : x∈C := (convexHull_min hSub hC) (by
    rw [convexHull_rangle_single_eq_stdSimplex]
    exact hx)
  exact H.2 y

end TFIMCKG
