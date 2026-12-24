module
public import TFIMCKG.DisorderedIsingBoundaryResponse
public import TFIMCKG.DisorderedPathGridCoupling
/-! Join the actual finite monotone coupling and the cited covariance
estimate. A bounded test of any fixed coarse time grid loses only the
number of its sampled times, not the fineness of the Trotter mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem disorderedLawMean_marginal {S T : Type*} [Fintype S] [Fintype T] (p : S→ℝ)
    (f : S→T) (F : T→ℝ) :
    disorderedLawMean (disorderedFiniteMarginal p f) F=disorderedLawMean p (F ∘ f) := by
  unfold disorderedLawMean disorderedFiniteMarginal
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have h (y : T) : (if f x=y then p x*F y else 0)=if f x=y then p x*F (f x) else 0 := by
    by_cases hy : f x=y <;> simp [hy]
  simp_rw [h,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Function.comp_apply]

section Ising
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype I]

theorem disorderedIsingGrid_coupled (src dst : E→V) (J : E→ℝ) (h k : V→ℝ)
    (hJ : ∀ e,0≤J e) (hh : ∀ x,h x≤k x) {n : ℕ} (probe : Fin n→V)
    (F : (Fin n→Bool)→ℝ) (hF : ∀ w,|F w|≤1) :
    |disorderedIsingMean src dst J k (fun s=>F (fun i=>s (probe i))) -
      disorderedIsingMean src dst J h (fun s=>F (fun i=>s (probe i)))|≤
    ∑ i, (disorderedIsingMean src dst J k (fun s=>spin (s (probe i))) -
      disorderedIsingMean src dst J h (fun s=>spin (s (probe i)))) := by
  obtain ⟨p,hp,hL,hR⟩ := disorderedIsing_monotone_coupling src dst J h k hJ hh
  let toGrid (s : SpinConfig V) : Fin n→Bool := fun i=>s (probe i)
  have hExpect (G : (Fin n→Bool)→ℝ) :
      disorderedIsingMean src dst J k (G ∘ toGrid)-disorderedIsingMean src dst J h (G ∘ toGrid) =
        ∑ z : DisorderedSpinPair V,p z*(G (toGrid z.1.2)-G (toGrid z.1.1)) := by
    unfold disorderedIsingMean
    rw [←hR,←hL,disorderedLawMean_marginal,disorderedLawMean_marginal]
    unfold disorderedLawMean
    simp only [Function.comp_apply,←Finset.sum_sub_distrib,mul_sub]
  have hTest (z : DisorderedSpinPair V) :
      |F (toGrid z.1.2)-F (toGrid z.1.1)|≤
        ∑ i,(spin (z.1.2 (probe i))-spin (z.1.1 (probe i))) := by
    exact disorderedGrid_diff_test (fun i=>z.2 (probe i)) F hF
  change |disorderedIsingMean src dst J k (F ∘ toGrid)-disorderedIsingMean src dst J h (F ∘ toGrid)| ≤ _
  rw [hExpect F]
  calc
    _ ≤ ∑ z : DisorderedSpinPair V,|p z*(F (toGrid z.1.2)-F (toGrid z.1.1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : DisorderedSpinPair V,p z * (∑ i,(spin (z.1.2 (probe i))-spin (z.1.1 (probe i)))) := by
      apply Finset.sum_le_sum
      intro z _
      rw [abs_mul,abs_of_nonneg (hp.1 z)]
      exact mul_le_mul_of_nonneg_left (hTest z) (hp.1 z)
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact (hExpect (fun w=>spin (w i))).symm

theorem disorderedIsingSpinMean_order (src dst : E→V) (J : E→ℝ) (h k : V→ℝ)
    (hJ : ∀ e,0≤J e) (hh : ∀ x,h x≤k x) (x : V) :
    disorderedIsingMean src dst J h (fun s=>spin (s x))≤
      disorderedIsingMean src dst J k (fun s=>spin (s x)) := by
  obtain ⟨p,hp,hL,hR⟩ := disorderedIsing_monotone_coupling src dst J h k hJ hh
  unfold disorderedIsingMean
  rw [←hL,←hR,disorderedLawMean_marginal,disorderedLawMean_marginal]
  unfold disorderedLawMean
  apply Finset.sum_le_sum
  intro z _
  have h := z.2 x
  have ht : spin (z.1.1 x)≤spin (z.1.2 x) := by
    cases hh : z.1.1 x <;> cases hk : z.1.2 x <;> simp_all [spin]
  exact mul_le_mul_of_nonneg_left ht (hp.1 z)

/-- External comparison inputs appear only as named mathematical
hypotheses. Coefficients (w) are actual positive collar strengths. -/
theorem disorderedIsingGridInfluence_of_DSS_BG (src dst : E→V) (J : E→ℝ)
    (h : V→ℝ) (x : I→V) (w : I→ℝ) (hw : ∀ i,0≤w i)
    (hJ : ∀ e,0≤J e) (hDSS : DisorderedDSSInput src dst J)
    (h₁ h₂ : V→ℝ)
    (h₁lo : ∀ v,disorderedCrossingField x w (-1) h v≤h₁ v)
    (h₂lo : ∀ v,disorderedCrossingField x w (-1) h v≤h₂ v)
    (h₁hi : ∀ v,h₁ v≤disorderedCrossingField x w 1 h v)
    (h₂hi : ∀ v,h₂ v≤disorderedCrossingField x w 1 h v)
    {n : ℕ} (probe : Fin n→V) (F : (Fin n→Bool)→ℝ) (hF : ∀ z,|F z|≤1)
    (B : Fin n→I→ℝ)
    (hBG : ∀ τ i,disorderedIsingZeroTwoPoint src dst J (probe τ) (x i)≤B τ i) :
    |disorderedIsingMean src dst J h₁ (fun s=>F (fun τ=>s (probe τ))) -
      disorderedIsingMean src dst J h₂ (fun s=>F (fun τ=>s (probe τ)))| ≤
      4 * ∑ τ,∑ i,w i*B τ i := by
  let hL := disorderedCrossingField x w (-1) h
  let hU := disorderedCrossingField x w 1 h
  let Q (a : V→ℝ) := disorderedIsingMean src dst J a (fun s=>F (fun τ=>s (probe τ)))
  let T := ∑ τ,∑ i,w i*B τ i
  have hB (k : V→ℝ) (hkL : ∀ v,hL v≤k v) (hkU : ∀ v,k v≤hU v) :
      |Q k-Q hL|≤2*T := by
    apply (disorderedIsingGrid_coupled src dst J hL k hJ hkL probe F hF).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro τ _
    have hUp := disorderedIsingSpinMean_order src dst J k hU hJ hkU (probe τ)
    have hResp := disorderedIsingBoundaryResponse_of_DSS src dst J h x w hw hDSS
      (probe τ) (B τ) (hBG τ)
    exact (sub_le_sub_right hUp _).trans hResp
  change |Q h₁-Q h₂|≤4*T
  calc
    _ = |(Q h₁-Q hL)+(Q hL-Q h₂)| := by congr 1;ring
    _ ≤ |Q h₁-Q hL|+|Q hL-Q h₂| := abs_add_le _ _
    _ = |Q h₁-Q hL|+|Q h₂-Q hL| := by rw [abs_sub_comm (Q hL)]
    _ ≤ 2*T+2*T := add_le_add (hB h₁ h₁lo h₁hi) (hB h₂ h₂lo h₂hi)
    _ = _ := by ring

end Ising
end TFIMCKG
