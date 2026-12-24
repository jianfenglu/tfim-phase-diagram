module
public import TFIMCKG.CriticalSimonTimeThreshold
public import TFIMCKG.CriticalSimonFreeDivergence
/-! Sum the exact integrated flux over genuine disjoint spatial shells in
a centered free square. Each boundary vertex pays at most four exits. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

theorem criticalTimeMean_centered_mono {r R : ℕ} (h : r < R)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (x y : Site (2*r+1)) :
    criticalTimeMean (2*r+1) .free K g x y ≤
      criticalTimeMean (2*R+1) .free K g (criticalCenteredEmbedding h x) (criticalCenteredEmbedding h y) := by
  apply le_of_tendsto_of_tendsto'
    (fkCriticalMeshAverage_tendsto_trace _ .free K g hK hg _ _)
    (fkCriticalMeshAverage_tendsto_trace _ .free K g hK hg _ _)
  intro n
  change criticalMeshMean (2*r+1) n .free K g x y ≤ criticalMeshMean (2*R+1) n .free K g
    (criticalCenteredEmbedding h x) (criticalCenteredEmbedding h y)
  unfold criticalMeshMean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro t _
  let a : FKTrotterVertex (2*r+1) n ↪ FKTrotterVertex (2*R+1) n :=
    (criticalCenteredEmbedding h).prodMap (Function.Embedding.refl _)
  let b : SpinSpatialBond (2*r+1) .free ↪ SpinSpatialBond (2*R+1) .free :=
    ⟨fun e=>criticalSplitBondEquiv h (.inl (.inl e)),fun _ _ he=>
      Sum.inl.inj (Sum.inl.inj ((criticalSplitBondEquiv h).injective he))⟩
  let e : FKTrotterEdge (2*r+1) n .free ↪ FKTrotterEdge (2*R+1) n .free :=
    ((b.prodMap (Function.Embedding.refl _)).sumMap a)
  change fkConnectionProb fkTrotterSrc fkTrotterDst (fkTrotterCoupling (b:=.free) K g) (x,0) (y,t) ≤
    fkConnectionProb fkTrotterSrc fkTrotterDst (fkTrotterCoupling (b:=.free) K g) (a (x,0)) (a (y,t))
  refine fieldCut_FK_embedding a e fkTrotterSrc fkTrotterDst fkTrotterSrc fkTrotterDst
    _ _ (fkTrotterCoupling_nonneg hK hg) (by rintro (⟨e,t⟩|⟨e,t⟩) <;> rfl) ?_ _ _
  rintro (⟨e,t⟩|⟨z,t⟩)
  · rcases criticalSplitBond_incidence h (.inl (.inl e)) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨Prod.ext h₁ rfl,Prod.ext h₂ rfl⟩
    · exact Or.inr ⟨Prod.ext h₁ rfl,Prod.ext h₂ rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

def criticalRadiusIndex (R : ℕ) (z : Site (2*R+1)) : ℕ :=
  max (max (R-z.1.val) (z.1.val-R)) (max (R-z.2.val) (z.2.val-R))

theorem criticalCenteredBoundary_radius {r R : ℕ} (h : r < R) (y : Site (2*r+1))
    (hy : criticalBoxBoundary r y) :
    criticalRadiusIndex R (criticalCenteredEmbedding h y) = r := by
  have h₁ := y.1.isLt
  have h₂ := y.2.isLt
  simp only [criticalBoxBoundary] at hy
  change max (max (R-(R-r+y.1.val)) (R-r+y.1.val-R))
    (max (R-(R-r+y.2.val)) (R-r+y.2.val-R)) = r
  omega

private def criticalExitFaceEmbedding {r R : ℕ} (h : r < R) (k : Fin 4) :
    Fin (2*r+1) ↪ Site (2*R+1) where
  toFun i := criticalCenteredEmbedding h (criticalExitInner r (k,i))
  inj' := by
    intro i j e
    have he := (criticalCenteredEmbedding h).injective e
    unfold criticalExitInner at he
    dsimp only at he
    split_ifs at he
    · exact congrArg Prod.snd he
    · exact congrArg Prod.snd he
    · exact congrArg Prod.fst he
    · exact congrArg Prod.fst he

theorem criticalExitFace_sum_le {r R : ℕ} (h : r < R)
    (f : Site (2*R+1) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ e : CriticalSquareExit r, f (criticalCenteredEmbedding h (criticalExitInner r e))) ≤
      4 * ∑ y ∈ Finset.univ.filter (fun y => criticalRadiusIndex R y = r), f y := by
  let S := Finset.univ.filter (fun y : Site (2*R+1) => criticalRadiusIndex R y = r)
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _k : Fin 4, ∑ y ∈ S, f y := by
      apply Finset.sum_le_sum
      intro k _
      let e := criticalExitFaceEmbedding h k
      have hs : Finset.univ.map e ⊆ S := by
        intro y hy
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,criticalCenteredBoundary_radius h _
          (criticalExitInner_on_boundary r (k,i))⟩
      change (∑ i, f (e i)) ≤ _
      rw [← Finset.sum_map Finset.univ e f]
      exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => hf y)
    _ = _ := by simp [S,nsmul_eq_mul]

/-- Linear lower bound for the actual critical free-square susceptibility,
derived from the ordered-side definition of the transition. -/
theorem criticalTimeSusceptibility_linear_of_thermalThreshold {g : ℝ}
    (hg : 0 < g) (hOrd : (thermalOrderedSet g).Nonempty) (R : ℕ) :
    let K := tfimThermalCriticalCoupling g
    (R:ℝ)/(4*K) ≤ criticalTimeSusceptibility (2*R+1) .free K g (criticalBoxCenter R) := by
  intro K
  have hK : 0 < K := critical_thermalThreshold_pos_simon hg.le hOrd
  let f (y : Site (2*R+1)) := criticalTimeMean (2*R+1) .free K g (criticalBoxCenter R) y
  let S (r : ℕ) := Finset.univ.filter (fun y : Site (2*R+1) => criticalRadiusIndex R y = r)
  have hf (y) : 0 ≤ f y := criticalTimeMean_nonneg _ _ _ _ hK.le hg _ _
  have hr (r : ℕ) (hrR : r < R) : 1/(4*K) ≤ ∑ y ∈ S r, f y := by
    have hc : criticalCenteredEmbedding hrR (criticalBoxCenter r) = criticalBoxCenter R := by
      apply Prod.ext <;> apply Fin.ext <;> change R-r+r=R <;> omega
    have ho := criticalTimeExit_at_threshold_simon hg hOrd r
    change 1 ≤ K * ∑ e : CriticalSquareExit r,
      criticalTimeMean (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r e) at ho
    apply (div_le_iff₀ (by positivity : 0 < 4*K)).mpr
    calc
      1 ≤ K * ∑ e : CriticalSquareExit r,
          criticalTimeMean (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r e) := ho
      _ ≤ K * ∑ e : CriticalSquareExit r, f (criticalCenteredEmbedding hrR (criticalExitInner r e)) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        apply Finset.sum_le_sum
        intro e _
        simpa only [f,← hc] using criticalTimeMean_centered_mono hrR K g hK.le hg
          (criticalBoxCenter r) (criticalExitInner r e)
      _ ≤ K * (4 * ∑ y ∈ S r, f y) := mul_le_mul_of_nonneg_left (criticalExitFace_sum_le hrR f hf) hK.le
      _ = _ := by ring
  change _ ≤ ∑ y, f y
  calc
    _ = ∑ _r ∈ Finset.range R, 1/(4*K) := by simp [nsmul_eq_mul]; ring
    _ ≤ ∑ r ∈ Finset.range R, ∑ y ∈ S r, f y := Finset.sum_le_sum
      (fun r hrR => hr r (Finset.mem_range.mp hrR))
    _ ≤ ∑ y, f y := by
      unfold S
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro y _
      by_cases he : criticalRadiusIndex R y ∈ Finset.range R
      · rw [Finset.sum_eq_single_of_mem (criticalRadiusIndex R y) he]
        · simp
        · intro r _ hne; simp [hne.symm]
      · refine (Finset.sum_eq_zero (fun r hr => ?_)).le.trans (hf y)
        have hn : criticalRadiusIndex R y ≠ r := fun h => he (h.symm ▸ hr)
        simp [hn]

theorem critical_free_susceptibility_unbounded_of_thermalThreshold {g : ℝ}
    (hg : 0 < g) (hOrd : (thermalOrderedSet g).Nonempty) :
    ∀ B : ℝ, ∃ r : ℕ, B ≤ criticalTimeSusceptibility (2*r+1) .free
      (tfimThermalCriticalCoupling g) g (criticalBoxCenter r) := by
  intro B
  let K := tfimThermalCriticalCoupling g
  have hK : 0 < K := critical_thermalThreshold_pos_simon hg.le hOrd
  obtain ⟨R,hR⟩ := exists_nat_ge (B*(4*K))
  exact ⟨R,((le_div_iff₀ (by positivity : 0 < 4*K)).mpr hR).trans
    (criticalTimeSusceptibility_linear_of_thermalThreshold hg hOrd R)⟩

theorem critical_periodic_susceptibility_divergence_of_thermalThreshold {g : ℝ}
    (hg : 0 < g) (hOrd : (thermalOrderedSet g).Nonempty) :
    Tendsto (fun L : ℕ => criticalTimeSusceptibility (L+1) .periodic
      (tfimThermalCriticalCoupling g) g (0,0)) atTop atTop :=
  critical_periodic_diverges_of_free_unbounded _ g (critical_thermalThreshold_pos_simon hg.le hOrd).le
    hg (critical_free_susceptibility_unbounded_of_thermalThreshold hg hOrd)

end TFIMCKG
