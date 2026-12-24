module

public import TFIMCKG.NewResults.Annulus.Free

/-!
# Conditioning on exterior bonds

Appendix J.8, p. 134, L5279. Embed the free graph in a finite host.
Only the law of the interior depends on the frozen exterior. The
circuit test reads the physical elbow labels in the interior alone.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

/-- The four labels record the rotated tiles, each with its original rods. -/
abbrev ElbowVertex (a b M : ℕ) :=
  Fin 4 × GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M

variable (a b M : ℕ) [NeZero (a+b+a)] {K g ρ : ℝ}
  {W F G : Type} [Fintype W] [Fintype F] [Fintype G]

section Embed
variable (v : ElbowVertex a b M ↪ W) (e : ElbowEdge a b M ↪ F)
  (s d : F ⊕ G → W) (J : F ⊕ G → ℝ)
  (hJ : 0 ≤ J)
  (he : ∀ i, (v (elbowSrc a b M i) = s (.inl (e i)) ∧
      v (elbowDst a b M i) = d (.inl (e i))) ∨
    (v (elbowSrc a b M i) = d (.inl (e i)) ∧ v (elbowDst a b M i) = s (.inl (e i))))
  (hc : ∀ i, elbowCoupling a b M K g i = J (.inl (e i)))

include hJ he hc in
/-- All other interior bonds can be present. No exterior bond is
admitted as a step of the walk. -/
theorem elbowFreeProbability_le_embedded (ω : G → Bool)
    (hω : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) ω) :
    elbowFreeProbability a b M K g ≤
      orderedFKWeightedEvent (fun U => fkBoundarySliceWeight s d J (U,ω))
        (fun U => elbowCircuit a b M (U ∘ e)) :=
  orderedFKExteriorSlice_embedded_ge v e (elbowSrc a b M) (elbowDst a b M) s d
    (elbowCoupling a b M K g) J hJ he hc ω hω (elbowCircuit a b M)
    (fun _ _ h h' => elbowCircuit.mono a b M h' h)

include hJ he hc in
/-- The same lower bound holds after conditioning on any positive-mass
event of the exterior, even one with no monotonicity property. -/
theorem elbowFreeProbability_le_exterior_event (B : (G → Bool) → Prop)
    (hB : 0 < ∑ ω, if B ω then finiteSlicePartition (fkBoundarySliceWeight s d J) ω else 0) :
    elbowFreeProbability a b M K g ≤
      finiteExteriorMean (fkBoundarySliceWeight s d J)
        (fun w => if elbowCircuit a b M (w.1 ∘ e) then 1 else 0) B := by
  refine (finiteExteriorMean_mem_Icc (fkBoundarySliceWeight s d J) _
    (fun _ => fkFreeBondMarginal_nonneg s d J hJ _) B _ 1 hB ?_).1
  intro ω _ hω
  constructor
  · exact (elbowFreeProbability_le_embedded a b M v e s d J hJ he hc ω hω).trans_eq
      (orderedFKWeightedEvent_eq_slice s d J ω (fun U => elbowCircuit a b M (U ∘ e)))
  rw [finiteSliceMean,div_le_iff₀ hω,one_mul,finiteSlicePartition]
  refine Finset.sum_le_sum fun U _ => mul_le_of_le_one_right ?_ ?_
  · exact fkFreeBondMarginal_nonneg s d J hJ _
  split <;> norm_num

end Embed

section Interior
variable (s d : ElbowEdge a b M ⊕ G → ElbowVertex a b M)
  (J : ElbowEdge a b M ⊕ G → ℝ)
  (hJ : 0 ≤ J)
  (hs : ∀ i, s (.inl i) = elbowSrc a b M i)
  (hd : ∀ i, d (.inl i) = elbowDst a b M i)
  (hc : ∀ i, J (.inl i) = elbowCoupling a b M K g i)
  (ω : G → Bool)
  (hω : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) ω)

include hJ hs hd hc hω in
/-- In particular, one may leave all elbow labels unchanged and
attach arbitrary nonnegative exterior couplings. -/
theorem elbowFreeProbability_le_exterior :
    elbowFreeProbability a b M K g ≤
      orderedFKWeightedEvent (fun U => fkBoundarySliceWeight s d J (U,ω)) (elbowCircuit a b M) :=
  elbowFreeProbability_le_embedded a b M (.refl _) (.refl _) s d J hJ
    (fun i => Or.inl ⟨(hs i).symm,(hd i).symm⟩) (fun i => (hc i).symm) ω
    (by convert hω using 2)

include hJ hs hd hc hω in
theorem elbowCircuit_exterior_ge (hK : 0 ≤ K) (hg : 0 < g)
    (hρ : ρ ≤ elbowOddProbability a b M K g) :
    2 * ρ ≤ orderedFKWeightedEvent (fun U => fkBoundarySliceWeight s d J (U,ω))
      (elbowCircuit a b M) :=
  (elbowFreeProbability_ge a b M hK hg hρ).trans
    (elbowFreeProbability_le_exterior a b M s d J hJ hs hd hc ω hω)

end Interior
end TFIMCKG
