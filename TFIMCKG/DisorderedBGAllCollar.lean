module
public import TFIMCKG.DisorderedBGDomain
/-! In (I1), the macroscopic BG bound is on the infinite lattice.
Supply its consequence for the enclosing free box, from the named
comparison theorem. All remaining finite patch, signed-pin and
time-grid transitions are exact Lean results. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

theorem disorderedBG_eventual_embedded_patch {V E S : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype S]
    (L : ℕ) (b : Boundary) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (src dst : E→V) (a : V↪Site L) (e : E↪{z // z∈bonds L b})
    (he : ∀ z,
      (a (src z)=(fkSpatialEdgePair (e z)).1 ∧ a (dst z)=(fkSpatialEdgePair (e z)).2)∨
      (a (src z)=(fkSpatialEdgePair (e z)).2 ∧ a (dst z)=(fkSpatialEdgePair (e z)).1))
    (x : V) (y : S→V) (B : ℝ)
    (hBG : ∀ z u, u∈Set.Icc (0:ℝ) 1 → tfimCriticalTraceCorrelation L b K g (a x) (a (y z)) u≤B)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : S, ∀ s t : Fin (n+1),
      disorderedIsingZeroTwoPoint (disorderedTrotterSource (N:=n+1) src) (disorderedTrotterTarget dst)
      (disorderedTrotterCoupling (fun _=>K/((n+1:ℕ):ℝ)) (g/((n+1:ℕ):ℝ))) (s,x) (t,y z)≤B+ε := by
  have h (z : S) : ∀ᶠ n : ℕ in atTop,
      ∀ j : Fin (n+1),fkCriticalMeshCorrelation L n b K g (a x) (a (y z)) j≤B+ε :=
    disorderedBG_eventual_finite_mesh L b K g hg (a x) (a (y z)) B (hBG z) ε hε
  have h' : ∀ᶠ n : ℕ in atTop,
      ∀ z : S,∀ j : Fin (n+1),fkCriticalMeshCorrelation L n b K g (a x) (a (y z)) j≤B+ε :=
    Filter.eventually_all.2 h
  filter_upwards [h'] with n hn z s t
  exact (disorderedPhysicalZeroPoint_le_box L n b K g hK hg src dst a e he x (y z) s t).trans (hn z (t-s))

end TFIMCKG
