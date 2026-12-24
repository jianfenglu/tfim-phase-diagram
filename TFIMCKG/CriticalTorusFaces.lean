module
public import TFIMCKG.CriticalCenteredFaces
public import TFIMCKG.CriticalTorusTranslation

/-! The manuscript's separating inner square and four faces on any
sufficiently large finite torus. One layer of unused coordinates is
enough to exclude wraparound on a bond incident to the inner square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

def criticalTorusInner {r L : ℕ} (h : 2*r+3 ≤ L) : Site (2*r+1) ↪ Site L :=
  (criticalCenteredEmbedding (Nat.lt_succ_self r)).trans
    (upperSquareSiteEmbedding (by omega : 2*(r+1)+1 ≤ L))

def criticalTorusFace {r L : ℕ} (h : 2*r+3 ≤ L) (e : CriticalSquareExit r) : Site L :=
  upperSquareSiteEmbedding (by omega : 2*(r+1)+1 ≤ L)
    (criticalExitOuter (Nat.lt_succ_self r) e)

def criticalTorusInside {r L : ℕ} (h : 2*r+3 ≤ L) : Finset (Site L) :=
  Finset.univ.map (criticalTorusInner h)

theorem criticalTorusInside_card {r L : ℕ} (h : 2*r+3 ≤ L) :
    (criticalTorusInside h).card = (2*r+1)^2 := by
  simp [criticalTorusInside,pow_two]

private theorem criticalPeriodicCoordinate_no_wrap {L : ℕ} (x y : Fin L)
    (hx : 1 ≤ x.val) (hx' : x.val+1 < L) :
    coordinateNeighbor .periodic x y = coordinateNeighbor .free x y := by
  change decide ((x.val+1)%L = y.val ∨ (y.val+1)%L=x.val) =
    decide (x.val+1=y.val ∨ y.val+1=x.val)
  have hy := y.isLt
  have he : ((y.val+1)%L = x.val) ↔ y.val+1=x.val := by
    by_cases hf : y.val+1 < L
    · rw [Nat.mod_eq_of_lt hf]
    · have hh : y.val+1 = L := by omega
      rw [hh,Nat.mod_self]
      omega
  simp only [Nat.mod_eq_of_lt hx',he]

theorem criticalTorusInner_middle {r L : ℕ} (h : 2*r+3 ≤ L) (x : Site (2*r+1)) :
    (1 ≤ (criticalTorusInner h x).1.val ∧ (criticalTorusInner h x).1.val+1 < L) ∧
    (1 ≤ (criticalTorusInner h x).2.val ∧ (criticalTorusInner h x).2.val+1 < L) := by
  have hx := x.1.isLt
  have hy := x.2.isLt
  change (1 ≤ r+1-r+x.1.val ∧ r+1-r+x.1.val+1 < L) ∧
    (1 ≤ r+1-r+x.2.val ∧ r+1-r+x.2.val+1 < L)
  omega

theorem criticalTorusInner_no_wrap {r L : ℕ} (h : 2*r+3 ≤ L) (x : Site (2*r+1)) (y : Site L) :
    adjacent .periodic (criticalTorusInner h x) y = adjacent .free (criticalTorusInner h x) y := by
  have hm := criticalTorusInner_middle h x
  simp only [adjacent,
    criticalPeriodicCoordinate_no_wrap _ _ hm.1.1 hm.1.2,
    criticalPeriodicCoordinate_no_wrap _ _ hm.2.1 hm.2.2]

theorem criticalUpperSquare_free_adjacent {M L : ℕ} (h : M ≤ L) (x y : Site M) :
    adjacent .free (upperSquareSiteEmbedding h x) (upperSquareSiteEmbedding h y) =
      adjacent .free x y := by
  have hn : (upperSquareSiteEmbedding h x ≠ upperSquareSiteEmbedding h y) ↔ x ≠ y :=
    not_congr (upperSquareSiteEmbedding h).injective.eq_iff
  have h₁ : ((Fin.castLE h x.1) = (Fin.castLE h y.1)) ↔ x.1 = y.1 := by
    simp [Fin.ext_iff]
  have h₂ : ((Fin.castLE h x.2) = (Fin.castLE h y.2)) ↔ x.2 = y.2 := by
    simp [Fin.ext_iff]
  change (decide (upperSquareSiteEmbedding h x ≠ upperSquareSiteEmbedding h y) &&
    ((decide (Fin.castLE h x.1 = Fin.castLE h y.1) &&
      coordinateNeighbor .free (Fin.castLE h x.2) (Fin.castLE h y.2)) ||
     (decide (Fin.castLE h x.2 = Fin.castLE h y.2) &&
      coordinateNeighbor .free (Fin.castLE h x.1) (Fin.castLE h y.1)))) = _
  simp only [hn,h₁,h₂]
  rfl

theorem criticalTorusInner_induced {r L : ℕ} (h : 2*r+3 ≤ L) (x y : Site (2*r+1)) :
    adjacent .periodic (criticalTorusInner h x) (criticalTorusInner h y) =
      adjacent .free x y := by
  rw [criticalTorusInner_no_wrap h]
  exact (criticalUpperSquare_free_adjacent (show 2*(r+1)+1 ≤ L by omega) _ _).trans
    (criticalCenteredEmbedding_adjacent_iff (Nat.lt_succ_self r) x y)

theorem criticalTorusFaces_outside {r L : ℕ} (h : 2*r+3 ≤ L) (e : CriticalSquareExit r) :
    criticalTorusFace h e ∉ criticalTorusInside h := by
  intro hmem
  obtain ⟨x,_,he⟩ := Finset.mem_map.mp hmem
  have hi := (upperSquareSiteEmbedding (show 2*(r+1)+1 ≤ L by omega)).injective he
  exact criticalExitOuter_outside (Nat.lt_succ_self r) e ⟨x,hi⟩

theorem criticalTorusFaces_adjacent {r L : ℕ} (h : 2*r+3 ≤ L) (e : CriticalSquareExit r) :
    adjacent .periodic (criticalTorusInner h (criticalExitInner r e)) (criticalTorusFace h e) = true := by
  rw [criticalTorusInner_no_wrap h]
  exact (criticalUpperSquare_free_adjacent (show 2*(r+1)+1 ≤ L by omega) _ _).trans
    (criticalExit_is_adjacent (Nat.lt_succ_self r) e)

theorem criticalTorusFaces_complete {r L : ℕ} (h : 2*r+3 ≤ L)
    (x : Site (2*r+1)) (z : Site L) (hz : z ∉ criticalTorusInside h)
    (hadj : adjacent .periodic (criticalTorusInner h x) z = true) :
    ∃! e : CriticalSquareExit r, criticalExitInner r e = x ∧ criticalTorusFace h e = z := by
  rw [criticalTorusInner_no_wrap h] at hadj
  have hx₁ := x.1.isLt
  have hx₂ := x.2.isLt
  have hadj' := hadj
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    coordinateNeighbor,Fin.ext_iff,criticalTorusInner,Function.Embedding.coe_trans,
    Function.comp_apply,criticalCenteredEmbedding,upperSquareSiteEmbedding,
    Function.Embedding.coeFn_mk,Fin.val_castLE] at hadj'
  have hzsmall : z.1.val < 2*(r+1)+1 ∧ z.2.val < 2*(r+1)+1 := by
    rcases hadj'.2 with ⟨ha,hb⟩|⟨ha,hb⟩
    · have hb' : r+1-r+x.2.val+1 = z.2.val ∨ z.2.val+1=r+1-r+x.2.val := of_decide_eq_true hb
      omega
    · have hb' : r+1-r+x.1.val+1 = z.1.val ∨ z.1.val+1=r+1-r+x.1.val := of_decide_eq_true hb
      omega
  let z₀ : Site (2*(r+1)+1) := (⟨z.1.val,hzsmall.1⟩,⟨z.2.val,hzsmall.2⟩)
  let f := upperSquareSiteEmbedding (show 2*(r+1)+1 ≤ L by omega)
  have hf : f z₀ = z := by ext <;> rfl
  have ho : ¬∃ y, criticalCenteredEmbedding (Nat.lt_succ_self r) y = z₀ := by
    rintro ⟨y,hy⟩
    apply hz
    exact Finset.mem_map.mpr ⟨y,Finset.mem_univ _,(congrArg f hy).trans hf⟩
  have ha : adjacent .free (criticalCenteredEmbedding (Nat.lt_succ_self r) x) z₀ = true := by
    rw [← criticalUpperSquare_free_adjacent (show 2*(r+1)+1 ≤ L by omega)]
    change adjacent .free (criticalTorusInner h x) (f z₀) = true
    rwa [hf]
  obtain ⟨e,he,hu⟩ := criticalFaces_complete_unique (Nat.lt_succ_self r) x z₀ ho ha
  refine ⟨e,⟨he.1,(congrArg f he.2).trans hf⟩,?_⟩
  intro q hq
  exact hu q ⟨hq.1, f.injective (hq.2.trans hf.symm)⟩

/-- The two external equilibrium inputs are precisely the pointwise finite
Simon–Lieb comparison for the literal induced square and divergence of
the periodic quantum susceptibility. The arithmetic, geometry,
translation, Trotter limit, and time-zero reduction are internal. -/
theorem criticalFreeShell_of_actual_torus_inputs (K g : ℝ)
    (hK : 0 < K) (hg : 0 < g)
    (hdiv : Tendsto (fun L : ℕ =>
      criticalTimeSusceptibility (L+1) .periodic K g (0,0)) atTop atTop)
    (hSL : ∀ r L : ℕ, ∀ h : 2*r+3 ≤ L+1, ∀ n : ℕ,
      criticalPointwiseSimonLieb n K g (criticalTorusInside h)
        (criticalTorusInner h (criticalBoxCenter r)) (criticalTorusFace h)) :
    ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      (1 / (8*K*Real.exp (2*g))) / ((r:ℝ)+1) ≤
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y := by
  apply criticalFreeShell_of_mesh_recursion K g hK hg (fun _ => (0,0)) hdiv
  intro r _
  filter_upwards [eventually_ge_atTop (2*r+2)] with L hL
  have h : 2*r+3 ≤ L+1 := by omega
  let x := criticalTorusInner h (criticalBoxCenter r)
  apply Eventually.of_forall
  intro n
  have he : criticalMeshSusceptibility (L+1) n .periodic K g x =
      criticalMeshSusceptibility (L+1) n .periodic K g (0,0) :=
    criticalMeshFullPair_susceptibility n K g (0,0) x 0
  rw [←he]
  exact criticalMesh_simonLieb_of_pointwise n K g hK.le hg (criticalTorusInside h)
    (criticalTorusInside_card h) x (criticalTorusFace h) (hSL r L h n)

end TFIMCKG
