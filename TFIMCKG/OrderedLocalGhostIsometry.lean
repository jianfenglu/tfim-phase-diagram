module
public import TFIMCKG.OrderedGhostStripTransport

/-! Boundary and line field labels may be reindexed independently of
spatial bonds. The exact local quantum magnetization is invariant. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical Topology

variable {V W E F H G : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype H] [Fintype G]

theorem orderedLocalGhostMeshMean_iso (M : ℕ) (ev : V ≃ W) (ee : E ≃ F) (eg : H ≃ G)
    (s d : E → V) (s' d' : F → W) (l : H → V) (l' : G → W)
    (he : orderedIncidenceIso ev ee s d s' d') (hl : ∀ h, ev (l h) = l' (eg h))
    (J : E → ℝ) (J' : F → ℝ) (B : H → ℝ) (B' : G → ℝ)
    (hJ : ∀ e, J e = J' (ee e)) (hB : ∀ h, B h = B' (eg h))
    (g : ℝ) (x : V) (i : Fin (M+1)) :
    orderedLocalGhostMeshMean M s d l J B g x i =
      orderedLocalGhostMeshMean M s' d' l' J' B' g (ev x) i := by
  let v := Equiv.sumCongr (orderedMeshVertexEquiv M ev) (Equiv.refl Unit)
  let e := Equiv.sumCongr (orderedMeshEdgeEquiv M ev ee) (Equiv.prodCongr eg (Equiv.refl (Fin (M+1))))
  unfold orderedLocalGhostMeshMean
  apply fkFreeConnection_iso v e _ _ _ _ _ _ ?_ ?_
  · rintro ((⟨e,i⟩|⟨x,i⟩)|⟨j,i⟩)
    · exact congrArg (· / ((M+1:ℕ):ℝ)) (hJ e)
    · rfl
    · exact congrArg (· / ((M:ℝ)+1)) (hB j)
  · rintro ((⟨e,i⟩|⟨x,i⟩)|⟨j,i⟩)
    · rcases he e with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact .inl ⟨congrArg (fun z => Sum.inl (z,i)) h1,congrArg (fun z => Sum.inl (z,i)) h2⟩
      · exact .inr ⟨congrArg (fun z => Sum.inl (z,i)) h1,congrArg (fun z => Sum.inl (z,i)) h2⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inl ⟨congrArg (fun z => Sum.inl (z,i)) (hl j),rfl⟩

theorem orderedLocalGhostQuantumMean_iso (ev : V ≃ W) (ee : E ≃ F) (eg : H ≃ G)
    (s d : E → V) (s' d' : F → W) (l : H → V) (l' : G → W)
    (he : orderedIncidenceIso ev ee s d s' d') (hl : ∀ h, ev (l h) = l' (eg h))
    (J : E → ℝ) (J' : F → ℝ) (B : H → ℝ) (B' : G → ℝ)
    (hJ : ∀ e, J e = J' (ee e)) (hB : ∀ h, B h = B' (eg h))
    (g : ℝ) (hg : 0 < g) (x : V) :
    orderedLocalGhostQuantumMean s d l J B g x =
      orderedLocalGhostQuantumMean s' d' l' J' B' g (ev x) := by
  have h := orderedLocalGhostMeshMean_tendsto s d l J B g hg x (fun _ => 0)
  have h' := orderedLocalGhostMeshMean_tendsto s' d' l' J' B' g hg (ev x) (fun _ => 0)
  exact tendsto_nhds_unique h ((h').congr fun M =>
    (orderedLocalGhostMeshMean_iso M ev ee eg s d s' d' l l' he hl J J' B B' hJ hB g x 0).symm)

end TFIMCKG
