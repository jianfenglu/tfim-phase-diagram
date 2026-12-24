module
public import TFIMCKG.DisorderedLatticeMetric
public import TFIMCKG.SpinBallGrowth
/-! The exact same free/periodic metric is used in both the LPPL
stopped-sweep and the Gaussian regional cuts. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {N : ℕ}

private theorem disorderedAscending_adj (b : Boundary) (i j w : Fin N)
    (h : i.val+1=j.val) : (tfimCutGraph N b).Adj (i,w) (j,w) := by
  have hne : i≠j := fun eq=>by have := congrArg Fin.val eq; omega
  have hb : coordinateNeighbor b i j=true := by
    cases b
    · simp [coordinateNeighbor,h]
    · simp [coordinateNeighbor,h,Nat.mod_eq_of_lt j.isLt]
  change adjacent b (i,w) (j,w)=true
  simp [adjacent,hne,hb]

private theorem disorderedAscending_dist (b : Boundary) (i w : Fin N)
    (k : ℕ) (h : i.val+k<N) :
    (tfimCutGraph N b).dist (i,w) (⟨i.val+k,h⟩,w)≤k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : i.val+k<N := by omega
    let mid : Site N := (⟨i.val+k,hk⟩,w)
    let dst : Site N := (⟨i.val+(k+1),h⟩,w)
    have hE : (tfimCutGraph N b).Adj mid dst := disorderedAscending_adj b _ _ _ (by dsimp [mid,dst]; omega)
    have hed := (SimpleGraph.dist_eq_one_iff_adj).mpr hE
    have htr := (tfimCutGraph_reachable b (i,w) mid).dist_triangle_left dst
    exact htr.trans (by rw [hed];exact Nat.add_le_add_right (ih hk) 1)

private theorem disorderedDirect_dist (b : Boundary) (i j w : Fin N) :
    (tfimCutGraph N b).dist (i,w) (j,w)≤Nat.dist i.val j.val := by
  have hUp (x y : Fin N) (hxy : x.val≤y.val) :
      (tfimCutGraph N b).dist (x,w) (y,w)≤y.val-x.val := by
    have hxy' : x.val+(y.val-x.val)=y.val := by omega
    have ht : x.val+(y.val-x.val)<N := by rw [hxy']; exact y.isLt
    have hEq : (⟨x.val+(y.val-x.val),ht⟩:Fin N)=y := Fin.ext hxy'
    simpa only [hEq] using disorderedAscending_dist b x w (y.val-x.val) ht
  by_cases h : i.val≤j.val
  · exact (hUp i j h).trans (by unfold Nat.dist;omega)
  · rw [SimpleGraph.dist_comm]
    exact (hUp j i (by omega)).trans (by unfold Nat.dist;omega)

private theorem disorderedWrap_dist (i j w : Fin N) :
    (tfimCutGraph N .periodic).dist (i,w) (j,w)≤N-Nat.dist i.val j.val := by
  by_cases he : i=j
  · subst j
    simp
  have hUp (x y : Fin N) (hxy : x.val<y.val) :
      (tfimCutGraph N .periodic).dist (x,w) (y,w)≤N-(y.val-x.val) := by
    let lo : Fin N := ⟨0,by omega⟩
    let hi : Fin N := ⟨N-1,by omega⟩
    have hn : (N-1)+1=N := by omega
    have hne : lo≠hi := by
      intro h
      have he := congrArg Fin.val h
      dsimp [lo,hi] at he
      omega
    have hcoord : coordinateNeighbor .periodic lo hi=true := by
      apply decide_eq_true_iff.mpr
      right
      change ((N-1)+1)%N=0
      rw [hn,Nat.mod_self]
    have hadj : (tfimCutGraph N .periodic).Adj (lo,w) (hi,w) := by
      change adjacent .periodic (lo,w) (hi,w)=true
      simp [adjacent,hne,hcoord]
    let G := tfimCutGraph N .periodic
    have hed : G.dist (lo,w) (hi,w)=1 := (SimpleGraph.dist_eq_one_iff_adj).mpr hadj
    have hx := disorderedDirect_dist .periodic x lo w
    have hy := disorderedDirect_dist .periodic hi y w
    have ht₁ := (tfimCutGraph_reachable .periodic (x,w) (lo,w)).dist_triangle_left (y,w)
    have ht₂ := (tfimCutGraph_reachable .periodic (lo,w) (hi,w)).dist_triangle_left (y,w)
    change G.dist (x,w) (y,w)≤_
    change G.dist (x,w) (lo,w)≤Nat.dist x.val lo.val at hx
    change G.dist (hi,w) (y,w)≤Nat.dist hi.val y.val at hy
    change G.dist (x,w) (y,w)≤G.dist (x,w) (lo,w)+G.dist (lo,w) (y,w) at ht₁
    change G.dist (lo,w) (y,w)≤G.dist (lo,w) (hi,w)+G.dist (hi,w) (y,w) at ht₂
    have hx' : G.dist (x,w) (lo,w)≤x.val := by
      apply hx.trans
      simp [lo,Nat.dist]
    have hy' : G.dist (hi,w) (y,w)≤N-1-y.val := by
      apply hy.trans
      dsimp [hi]
      unfold Nat.dist
      omega
    omega
  have hv : i.val≠j.val := fun h=>he (Fin.ext h)
  by_cases h : i.val<j.val
  · exact (hUp i j h).trans (by unfold Nat.dist;omega)
  · rw [SimpleGraph.dist_comm]
    exact (hUp j i (by omega)).trans (by unfold Nat.dist;omega)

private theorem disorderedRow_dist (b : Boundary) (i j w : Fin N) :
    (tfimCutGraph N b).dist (i,w) (j,w)≤disorderedCoordinateDistance b i j := by
  cases b
  · exact disorderedDirect_dist .free i j w
  · exact le_min (disorderedDirect_dist .periodic i j w) (disorderedWrap_dist i j w)

private def disorderedSwapGraph (b : Boundary) : (tfimCutGraph N b) →g (tfimCutGraph N b) where
  toFun := Prod.swap
  map_rel' := by
    intro x y h
    have h' : adjacent b x y=true := h
    change adjacent b x.swap y.swap=true
    simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Prod.fst_swap,Prod.snd_swap]
      at h' ⊢
    have hne : x.swap≠y.swap := fun e=>h'.1 ((Equiv.prodComm _ _).injective e)
    exact ⟨hne,h'.2.elim Or.inr Or.inl⟩

theorem disorderedLatticeDistance_eq_graph (b : Boundary) (x y : Site N) :
    disorderedLatticeDistance b x y=(tfimCutGraph N b).dist x y := by
  have hl {u v : Site N} (p : (tfimCutGraph N b).Walk u v) :
      disorderedLatticeDistance b u v≤p.length := by
    induction p with
    | nil => simp [disorderedLatticeDistance_self]
    | @cons u v w a p ih =>
      have ha : adjacent b u v=true := a
      have he := disorderedAdjacent_distance b u v ha
      exact (disorderedLatticeDistance_triangle b u v w).trans
        (by simpa [SimpleGraph.Walk.length_cons,Nat.add_comm] using Nat.add_le_add he ih)
  obtain ⟨p,hp⟩ := (tfimCutGraph_reachable b x y).exists_walk_length_eq_dist
  apply le_antisymm (hp ▸ hl p)
  let z : Site N := (y.1,x.2)
  have h₁ : (tfimCutGraph N b).dist x z≤disorderedCoordinateDistance b x.1 y.1 :=
    disorderedRow_dist b x.1 y.1 x.2
  have hv := disorderedRow_dist b x.2 y.2 y.1
  obtain ⟨w,hw⟩ := (tfimCutGraph_reachable b (x.2,y.1) (y.2,y.1)).exists_walk_length_eq_dist
  have he := SimpleGraph.dist_le (w.map (disorderedSwapGraph b))
  rw [SimpleGraph.Walk.length_map,hw] at he
  change (tfimCutGraph N b).dist z y≤_ at he
  exact ((tfimCutGraph_reachable b x z).dist_triangle_left y).trans
    (Nat.add_le_add h₁ (he.trans hv))

end TFIMCKG
