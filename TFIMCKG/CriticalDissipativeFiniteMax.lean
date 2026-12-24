module
public import TFIMCKG.RealTimeLightCone
public import Mathlib.Topology.Order.Lattice

/-! A dimension-free finite family version of integral Grönwall. The
coefficients are indexed by *labels*, so equal shell support sets may
occur many times. The only parameter appearing in the growth is a
weighted row bound, not either index cardinality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Classical Topology BigOperators Interval

variable {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]

private def criticalFiniteInfluenceMax (w : ι→ℝ) (b : ι→ℝ→ℝ) (t : ℝ) : ℝ :=
  (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun i=>b i t/w i)

private theorem criticalFiniteInfluenceMax_ge (w : ι→ℝ) (b : ι→ℝ→ℝ) (t : ℝ) (i : ι) :
    b i t/w i≤criticalFiniteInfluenceMax w b t :=
  Finset.le_sup' (fun i=>b i t/w i) (Finset.mem_univ i)

theorem critical_dissipative_weighted_finite_max
    (w : ι→ℝ) (hw : ∀ i,0<w i) (b : ι→ℝ→ℝ)
    (hb : ∀ i,Continuous (b i)) (hb₀ : ∀ i t,0≤b i t)
    (target : α→ι) (a : ι→α→ℝ) (ha : ∀ i j,0≤a i j)
    (κ B : ℝ) (hκ : 0≤κ)
    (hRow : ∀ i,∑ j,a i j*w (target j)≤κ*w i)
    (hInit : ∀ i,b i 0≤B*w i)
    (hRec : ∀ i t,0≤t → b i t≤b i 0+∑ j,a i j*∫ s in (0:ℝ)..t,b (target j) s)
    (i : ι) (t : ℝ) (ht : 0≤t) :
    b i t≤B*w i*Real.exp (κ*t) := by
  let M := criticalFiniteInfluenceMax w b
  have hM (s : ℝ) (j : ι) : b j s≤w j*M s := by
    have hh := (div_le_iff₀ (hw j)).mp (criticalFiniteInfluenceMax_ge w b s j)
    exact hh.trans_eq (mul_comm _ _)
  have hMc : Continuous M := by
    unfold M criticalFiniteInfluenceMax
    exact Continuous.finset_sup'_apply Finset.univ_nonempty
      (fun j _=>(hb j).div_const (w j))
  have hMn (s : ℝ) : 0≤M s := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact (div_nonneg (hb₀ j s) (hw j).le).trans (criticalFiniteInfluenceMax_ge w b s j)
  have hMinit : M 0≤B := by
    unfold M criticalFiniteInfluenceMax
    apply Finset.sup'_le
    intro j _
    exact (div_le_iff₀ (hw j)).2 (hInit j)
  have hMrec (u : ℝ) (hu : 0≤u) :
      M u≤M 0+κ*∫ s in (0:ℝ)..u,M s := by
    let I := ∫ s in (0:ℝ)..u,M s
    have hI : 0≤I := intervalIntegral.integral_nonneg hu (fun s _=>hMn s)
    have hInt (j : ι) : (∫ s in (0:ℝ)..u,b j s)≤w j*I := by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hu ((hb j).intervalIntegrable _ _) ((hMc.const_mul _).intervalIntegrable _ _)
      exact fun s _=>hM s j
    unfold M at ⊢
    change (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun j=>b j u/w j)≤M 0+κ*I
    apply Finset.sup'_le
    intro j _
    apply (div_le_iff₀ (hw j)).2
    calc
      b j u ≤ b j 0+∑ k,a j k*∫ s in (0:ℝ)..u,b (target k) s := hRec j u hu
      _ ≤ w j*M 0+∑ k,a j k*(w (target k)*I) :=
        add_le_add (hM 0 j) (Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (hInt (target k)) (ha j k))
      _ = w j*M 0+(∑ k,a j k*w (target k))*I := by
        rw [Finset.sum_mul]
        simp only [mul_assoc]
      _ ≤ w j*M 0+(κ*w j)*I :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (hRow j) hI)
      _ = (M 0+κ*I)*w j := by ring
  have hMfinal := lightCone_gronwall hMc hMn hκ hMrec ht
  calc
    b i t≤w i*M t := hM t i
    _ ≤ w i*(M 0*Real.exp (κ*t)) := mul_le_mul_of_nonneg_left hMfinal (hw i).le
    _ ≤ w i*(B*Real.exp (κ*t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMinit (Real.exp_pos _).le) (hw i).le
    _ = B*w i*Real.exp (κ*t) := by ring

end TFIMCKG
