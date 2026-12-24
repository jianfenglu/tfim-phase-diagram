module
public import TFIMCKG.CriticalSimonTorusApplication
/-! Transfer divergence of the literal sequence of centered free-square
susceptibilities to the periodic family, uniformly for all sufficiently
large sides. No monotonicity in periodic side length is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology Matrix ComplexOrder

theorem criticalMeshMean_le_torus {r L : ℕ} (h : 2*r+3 ≤ L)
    (n : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (x y : Site (2*r+1)) :
    criticalMeshMean (2*r+1) n .free K g x y ≤
      criticalMeshMean L n .periodic K g (criticalTorusInner h x) (criticalTorusInner h y) := by
  unfold criticalMeshMean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro t _
  let a := simonTorusInnerVertex h n
  let s := fkTrotterSrc (L:=L) (M:=n) (b:=.periodic)
  let d := fkTrotterDst (L:=L) (M:=n) (b:=.periodic)
  let J := fkTrotterCoupling (L:=L) (M:=n) (b:=.periodic) K g
  let B := simonInsideWeight s d (Set.range a) J
  have he := simonTorusInner_connection h n K g (x,0) (y,t)
  change fkConnectionProb s d B (a (x,0)) (a (y,t)) = _ at he
  change fkConnectionProb fkTrotterSrc fkTrotterDst (fkTrotterCoupling (b:=.free) K g)
    (x,0) (y,t) ≤ fkConnectionProb s d J (a (x,0)) (a (y,t))
  rw [← he]
  have hJ (e) : 0 ≤ J e := fkTrotterCoupling_nonneg hK hg e
  have hB (e) : 0 ≤ B e := by
    unfold B simonInsideWeight
    split_ifs <;> first | exact hJ e | exact le_rfl
  have hBJ (e) : B e ≤ J e := by
    unfold B simonInsideWeight
    split_ifs <;> first | exact hJ e | exact le_rfl
  apply fkFreeAverage_coupling_mono s d _ _ hB hBJ
  · intro w; split <;> norm_num
  · intro w z h
    by_cases hw : fkIntrinsicConnected s d w (a (x,0)) (a (y,t))
    · simp [hw,fkIntrinsicConnected_mono h hw]
    · simp [hw]; split <;> norm_num

theorem criticalMeshSusceptibility_free_le_periodic {r L : ℕ} [NeZero L] (h : 2*r+3 ≤ L)
    (n : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    criticalMeshSusceptibility (2*r+1) n .free K g (criticalBoxCenter r) ≤
      criticalMeshSusceptibility L n .periodic K g (0,0) := by
  let x := criticalTorusInner h (criticalBoxCenter r)
  have he : criticalMeshSusceptibility L n .periodic K g x =
      criticalMeshSusceptibility L n .periodic K g (0,0) :=
    criticalMeshFullPair_susceptibility n K g (0,0) x 0
  rw [← he]
  unfold criticalMeshSusceptibility
  let f := fun z : Site L => criticalMeshMean L n .periodic K g x z
  have hf (z) : 0 ≤ f z := by
    unfold f criticalMeshMean
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun t _ => (fkCriticalMeshCorrelation_mem_unit L n .periodic K g hK hg x z t).1)
  calc
    _ ≤ ∑ z : Site (2*r+1), f (criticalTorusInner h z) :=
      Finset.sum_le_sum (fun z _ => criticalMeshMean_le_torus h n K g hK hg _ z)
    _ = ∑ z ∈ Finset.univ.map (criticalTorusInner h), f z :=
      (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => hf z)

theorem criticalTimeSusceptibility_free_le_periodic {r L : ℕ} [NeZero L] (h : 2*r+3 ≤ L)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    criticalTimeSusceptibility (2*r+1) .free K g (criticalBoxCenter r) ≤
      criticalTimeSusceptibility L .periodic K g (0,0) :=
  le_of_tendsto_of_tendsto' (criticalMeshSusceptibility_tendsto _ .free K g hK hg _)
    (criticalMeshSusceptibility_tendsto _ .periodic K g hK hg _)
    (fun n => criticalMeshSusceptibility_free_le_periodic h n K g hK hg)

theorem critical_periodic_diverges_of_free_unbounded (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hdiv : ∀ B : ℝ, ∃ r : ℕ, B ≤ criticalTimeSusceptibility (2*r+1) .free K g (criticalBoxCenter r)) :
    Tendsto (fun L : ℕ => criticalTimeSusceptibility (L+1) .periodic K g (0,0)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  obtain ⟨r,hr⟩ := hdiv B
  filter_upwards [eventually_ge_atTop (2*r+2)] with L hL
  exact hr.trans (criticalTimeSusceptibility_free_le_periodic (L:=L+1) (by omega) K g hK hg)

/-- Literal manuscript Lemmas 5.2–5.3 at positive transverse field,
from the actual free-square susceptibility divergence alone. -/
theorem criticalFreeShell_of_free_susceptibility_unbounded (K g : ℝ)
    (hK : 0 < K) (hg : 0 < g)
    (hdiv : ∀ B : ℝ, ∃ r : ℕ, B ≤ criticalTimeSusceptibility (2*r+1) .free K g (criticalBoxCenter r)) :
    ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      (1 / (8*K*Real.exp (2*g))) / ((r:ℝ)+1) ≤
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y :=
  criticalFreeShell_of_periodic_susceptibility_divergence K g hK hg
    (critical_periodic_diverges_of_free_unbounded K g hK.le hg hdiv)

end TFIMCKG
