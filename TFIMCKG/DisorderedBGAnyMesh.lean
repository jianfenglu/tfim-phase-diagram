module
public import TFIMCKG.DisorderedBGAllCollar
/-! The BG input on the enclosing box applies to every large mesh
denominator, including the meshes divisible by the adaptive grid size. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

theorem disorderedBG_all_large_mesh {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype S]
    (L : ℕ) (b : Boundary) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (src dst : E→V) (a : V↪Site L) (e : E↪{z // z∈bonds L b})
    (he : ∀ z,
      (a (src z)=(fkSpatialEdgePair (e z)).1 ∧ a (dst z)=(fkSpatialEdgePair (e z)).2)∨
      (a (src z)=(fkSpatialEdgePair (e z)).2 ∧ a (dst z)=(fkSpatialEdgePair (e z)).1))
    (x : V) (y : S→V) (B : ℝ)
    (hBG : ∀ z u,u∈Set.Icc (0:ℝ) 1 → tfimCriticalTraceCorrelation L b K g (a x) (a (y z)) u≤B)
    (ε : ℝ) (hε : 0<ε) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀≤N → ∀ z : S, ∀ s t : Fin N,
      disorderedIsingZeroTwoPoint (disorderedTrotterSource (N:=N) src) (disorderedTrotterTarget dst)
        (disorderedTrotterCoupling (fun _=>K/(N:ℝ)) (g/(N:ℝ))) (s,x) (t,y z)≤B+ε := by
  obtain ⟨n,hn⟩ := (eventually_atTop.mp (disorderedBG_eventual_embedded_patch L b K g hK hg
    src dst a e he x y B hBG ε hε))
  refine ⟨n+1,?_⟩
  intro N hNe hN z s t
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N =>
    exact hn N (Nat.le_of_succ_le_succ hN) z s t

end TFIMCKG
