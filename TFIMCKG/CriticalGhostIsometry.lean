module
public import TFIMCKG.CriticalQuantumShell

/-! Reindex spatial sites and bonds before introducing the periodic
time mesh and its permanent field ghost. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Topology
open Filter
variable {V V' E E' H : Type*} [Fintype V] [Fintype V']
    [Fintype E] [Fintype E'] [Fintype H]

theorem ghostTrotterMean_iso (v : V ≃ V') (f : E ≃ E')
    (s d : E → V) (s' d' : E' → V') (h : H → V)
    (J : E → ℝ) (J' : E' → ℝ) (B : H → ℝ) (g : ℝ)
    (hJ : ∀ e, J e = J' (f e))
    (hf : ∀ e, (v (s e) = s' (f e) ∧ v (d e) = d' (f e)) ∨
      (v (s e) = d' (f e) ∧ v (d e) = s' (f e)))
    (x : V) (M : ℕ) (t : Fin (M+1)) :
    ghostTrotterMean M s d h J B g x t =
      ghostTrotterMean M s' d' (v ∘ h) J' B g (v x) t := by
  let T := Fin (M+1)
  let ev : GhostTrotterVertex V M ≃ GhostTrotterVertex V' M :=
    Equiv.sumCongr (Equiv.prodCongr v (Equiv.refl T)) (Equiv.refl Unit)
  let ee : GhostTrotterEdge V E H M ≃ GhostTrotterEdge V' E' H M :=
    Equiv.sumCongr
      (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl T)) (Equiv.prodCongr v (Equiv.refl T)))
      (Equiv.refl (H × T))
  unfold ghostTrotterMean
  refine fkFreeConnection_iso ev ee _ _ _ _ _ _ ?_ ?_ (.inr ()) (.inl (x,t))
  · rintro ((⟨e,t'⟩|⟨a,t'⟩)|⟨a,t'⟩)
    · change J e / ((M+1 : ℕ) : ℝ) = J' (f e) / ((M+1 : ℕ) : ℝ)
      rw [hJ]
    · rfl
    · rfl
  · rintro ((⟨e,t'⟩|⟨a,t'⟩)|⟨a,t'⟩)
    · rcases hf e with ⟨hs,hd⟩|⟨hs,hd⟩
      · left
        exact ⟨congrArg (fun y => Sum.inl (y,t')) hs,
          congrArg (fun y => Sum.inl (y,t')) hd⟩
      · right
        exact ⟨congrArg (fun y => Sum.inl (y,t')) hs,
          congrArg (fun y => Sum.inl (y,t')) hd⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩

theorem ghostPinnedQuantumMean_iso (v : V ≃ V') (f : E ≃ E')
    (s d : E → V) (s' d' : E' → V') (h : H → V)
    (J : E → ℝ) (J' : E' → ℝ) (B : H → ℝ) (g : ℝ) (hg : 0 < g)
    (hJ : ∀ e, J e = J' (f e))
    (hf : ∀ e, (v (s e) = s' (f e) ∧ v (d e) = d' (f e)) ∨
      (v (s e) = d' (f e) ∧ v (d e) = s' (f e))) (x : V) :
    ghostPinnedQuantumMean s d h J B g x =
      ghostPinnedQuantumMean s' d' (v ∘ h) J' B g (v x) := by
  have h₁ : Tendsto (fun M => ghostTrotterMean M s d h J B g x 0) atTop
      (𝓝 (ghostPinnedQuantumMean s d h J B g x)) :=
    ghost_trotterMean_tendsto_pinnedQuantum s d h J B g hg x
  have h₂ : Tendsto (fun M => ghostTrotterMean M s' d' (v ∘ h) J' B g (v x) 0) atTop
      (𝓝 (ghostPinnedQuantumMean s' d' (v ∘ h) J' B g (v x))) :=
    ghost_trotterMean_tendsto_pinnedQuantum s' d' (v ∘ h) J' B g hg (v x)
  have he : (fun M => ghostTrotterMean M s d h J B g x 0) =
      (fun M => ghostTrotterMean M s' d' (v ∘ h) J' B g (v x) 0) :=
    funext fun M => ghostTrotterMean_iso v f s d s' d' h J J' B g hJ hf x M 0
  rw [he] at h₁
  exact tendsto_nhds_unique h₁ h₂

end TFIMCKG
