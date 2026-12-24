module
public import TFIMCKG.DisorderedSusceptibilityWorldlineRegistration

/-! Construct the canonical free infinite-volume marked profile directly,
with no assumption of thermodynamic convergence. The standard imported
sharpness theorem only has to identify this free profile and give its
finite susceptibility. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators Classical

/-- The monotonicity is free square versus the same centered points in
a larger free square. The original time mesh and mark are unchanged. -/
theorem disorderedSusceptibility_mesh_marked_centered_mono {r R : ℕ} (h : r<R)
    (n : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g) (x y : Site (2*r+1)) (t : Fin (n+1)) :
    fkCriticalMeshCorrelation (2*r+1) n .free K g x y t≤
      fkCriticalMeshCorrelation (2*R+1) n .free K g
        (criticalCenteredEmbedding h x) (criticalCenteredEmbedding h y) t := by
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

theorem disorderedSusceptibility_trace_centered_mono {r R : ℕ} (h : r<R)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (x y : Site (2*r+1)) {u : ℝ}
    (hu : u∈Set.Icc (0:ℝ) 1) :
    tfimCriticalTraceCorrelation (2*r+1) .free K g x y u≤
      tfimCriticalTraceCorrelation (2*R+1) .free K g
        (criticalCenteredEmbedding h x) (criticalCenteredEmbedding h y) u :=
  le_of_tendsto_of_tendsto'
    (disorderedBG_fk_mesh_rightTime_tendsto (2*r+1) .free K g hg x y u hu)
    (disorderedBG_fk_mesh_rightTime_tendsto (2*R+1) .free K g hg
      (criticalCenteredEmbedding h x) (criticalCenteredEmbedding h y) u hu)
    (fun n=>disorderedSusceptibility_mesh_marked_centered_mono h n K g hK hg x y _)

theorem disorderedEmbeddedTrace_mono (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (z : DisorderedLatticeOffset) {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    Monotone (fun R=>disorderedEmbeddedTrace K g R z u) := by
  intro r R hr
  rcases hr.eq_or_lt with hr|hr
  · subst R
    exact le_rfl
  by_cases hz : disorderedSusceptibilityFits r z
  · have hc : criticalCenteredEmbedding hr (criticalBoxCenter r)=criticalBoxCenter R := by
      apply Prod.ext <;> apply Fin.ext <;> change R-r+r=R <;> omega
    have h := disorderedSusceptibility_trace_centered_mono hr K g hK hg (criticalBoxCenter r)
      (disorderedSusceptibilitySite r z hz) hu
    rw [hc,disorderedSusceptibilitySite_centered hr z hz] at h
    simpa only [disorderedEmbeddedTrace,dite_eq_left hz,
      dite_eq_left (disorderedSusceptibilityFits_mono hr.le hz)] using h
  · calc
      disorderedEmbeddedTrace K g r z u = 0 := by simp only [disorderedEmbeddedTrace,dite_eq_right hz]
      _ ≤ disorderedEmbeddedTrace K g R z u := (disorderedEmbeddedTrace_mem_unit K g hK hg R z hu).1

def disorderedInfiniteFreeTrace (K g : ℝ) (z : DisorderedLatticeOffset) (u : ℝ) : ℝ :=
  ⨆ R : ℕ,disorderedEmbeddedTrace K g R z u

theorem disorderedInfiniteFreeTrace_tendsto (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (z : DisorderedLatticeOffset) {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    Tendsto (fun R=>disorderedEmbeddedTrace K g R z u) atTop
      (𝓝 (disorderedInfiniteFreeTrace K g z u)) := by
  apply tendsto_atTop_ciSup (disorderedEmbeddedTrace_mono K g hK hg z hu)
  exact ⟨1,by rintro _ ⟨R,rfl⟩; exact (disorderedEmbeddedTrace_mem_unit K g hK hg R z hu).2⟩

theorem disorderedInfiniteFreeTrace_registration (K g : ℝ) (hK : 0≤K) (hg : 0<g) :
    DisorderedLocalTraceRegistration K g (disorderedInfiniteFreeTrace K g) :=
  fun z=>Eventually.of_forall fun _ hu=>
    disorderedInfiniteFreeTrace_tendsto K g hK hg z ⟨hu.1.le,hu.2⟩

/-- External Eq. (6.10)/Theorem 6.6 input, now expressed only as summability
of the constructed infinite free susceptibility at the thermal parameters. -/
def DisorderedInfiniteFreeSummabilitySharpness : Prop :=
  ∀ K g : ℝ,0≤K → 0<g → K<tfimThermalCriticalCoupling g →
    Summable (fun z=>∫ u in (0:ℝ)..1,disorderedInfiniteFreeTrace K g z u)

theorem disorderedWorldlineSharpness_of_canonical_free
    (h : DisorderedInfiniteFreeSummabilitySharpness) :
    DisorderedWorldlineSusceptibilitySharpness := by
  intro K g hK hg hsub
  exact ⟨_,disorderedInfiniteFreeTrace_registration K g hK hg,h K g hK hg hsub⟩

end TFIMCKG
