module
public import TFIMCKG.DisorderedFiniteMarkov
public import TFIMCKG.PauliCommutant
/-! Uniqueness of the stationary law of a reversible spin kernel whose
single-bit flips have positive transition probabilities. The proof is
a maximum principle for the ratio to the faithful Gibbs law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem disorderedSpin_stationary_unique (K : SpinConfig ι→SpinConfig ι→ℝ)
    (hK : disorderedFiniteStochastic K)
    (μ p : SpinConfig ι→ℝ) (hμ : disorderedFiniteLaw μ) (hp : disorderedFiniteLaw p)
    (hμpos : ∀ s,0<μ s)
    (hRev : ∀ s t, μ s*K s t=μ t*K t s)
    (hFlip : ∀ i s, 0<K s (flip i s))
    (hpStat : disorderedFinitePush K p=p) :
    p=μ := by
  let F (s : SpinConfig ι) := p s/μ s
  have hF (s : SpinConfig ι) : ∑ t,K s t*F t=F s := by
    have h := congrFun hpStat s
    change (∑ t,p t*K t s)=p s at h
    calc
      _ = (∑ t,p t*K t s)/μ s := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro t _
        unfold F
        apply (eq_div_iff (hμpos s).ne').mpr
        calc
          _ = (μ s*K s t)*p t/μ t := by ring
          _ = p t*K t s := by
            rw [hRev s t]
            apply (div_eq_iff (hμpos t).ne').mpr
            ring
      _ = _ := by rw [h]
  obtain ⟨m,hm⟩ := Finite.exists_max F
  have hNext (s : SpinConfig ι) (hs : F s=F m) (i : ι) : F (flip i s)=F m := by
    have hZero : ∑ t, K s t*(F m-F t)=0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,←Finset.sum_mul,(hK s).2,one_mul,hF,hs,sub_self]
    have hSum : K s (flip i s)*(F m-F (flip i s))≤0 := by
      rw [←hZero]
      exact Finset.single_le_sum (f:=fun t=>K s t*(F m-F t))
        (fun t _=>mul_nonneg ((hK s).1 _) (sub_nonneg.mpr (hm t))) (Finset.mem_univ _)
    exact le_antisymm (hm _) (by
      have ht : F m-F (flip i s) ≤ 0 := nonpos_of_mul_nonpos_right hSum (hFlip i s)
      linarith)
  let M (s : SpinConfig ι) : Prop := F s=F m
  have hInv (i : ι) (s : SpinConfig ι) : M (flip i s)=M s := by
    apply propext
    exact ⟨fun h=>by simpa only [flip_flip] using hNext (flip i s) h i,fun h=>hNext s h i⟩
  have hAll (s : SpinConfig ι) : F s=F m := by
    have h1 := eq_of_flip_invariant M hInv s
    have h2 := eq_of_flip_invariant M hInv m
    have hh : M m := rfl
    exact (h1.trans h2.symm).mpr hh
  have hpμ (s : SpinConfig ι) : p s=F m*μ s := by
    exact (div_eq_iff (hμpos s).ne').mp (hAll s)
  have hmOne : F m=1 := by
    have h := hp.2
    simp_rw [hpμ] at h
    rwa [←Finset.mul_sum,hμ.2,mul_one] at h
  funext s
  rw [hpμ,hmOne,one_mul]

end TFIMCKG
