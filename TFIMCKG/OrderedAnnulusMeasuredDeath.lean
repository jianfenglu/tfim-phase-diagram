module
public import TFIMCKG.OrderedAnnulusAmbientMeasured

/-! A concrete no-inward-bridge trial from an old regional profile.
Fresh support enumerates the actual inward graph bonds, and
success kills the chosen old label at its first inward crossing. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {E V L : Type*} [Fintype E]

def orderedAnnulusCrossBonds (s d : E → V) (R : V → Prop) : Finset E :=
  Finset.univ.filter fun e => (R (s e) ∧ ¬R (d e)) ∨ (R (d e) ∧ ¬R (s e))

def orderedAnnulusCrossOrigin (s d : E → V) (R : V → Prop) (e : E) : V :=
  if R (s e) then s e else d e

def orderedAnnulusMeasuredDeathWindow (M : ℕ) (s d : E → V) (R : V → Prop)
    (label : V × Fin (M+1) → L) (i : L) (e : E) : Finset (Fin (M+1)) :=
  orderedAnnulusClockWindow M label (orderedAnnulusCrossOrigin s d R e) i

theorem orderedAnnulusMeasuredDeath_fresh (M : ℕ) (s d : E → V) (R : V → Prop)
    (label : V × Fin (M+1) → L) (i : L)
    (e : GraphFKEdge V E M)
    (he : e ∈ orderedAnnulusDyingSupport M (orderedAnnulusCrossBonds s d R)
      (orderedAnnulusMeasuredDeathWindow M s d R label i)) :
    ¬(R (graphFKSrc s e).1 ∧ R (graphFKDst d e).1) := by
  obtain ⟨b,hb,hE⟩ := Finset.mem_biUnion.mp he
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hE
  have h := (Finset.mem_filter.mp hb).2
  change ¬(R (s b) ∧ R (d b))
  exact fun hR => h.elim (fun hh => hh.2 hR.2) (fun hh => hh.2 hR.1)

theorem orderedAnnulusMeasuredDeath_closed (M : ℕ) (s d : E → V) (R : V → Prop)
    (label : V × Fin (M+1) → L) (i : L)
    (a : GraphFKEdge V E M → Bool)
    (hAll : orderedFKAllValue (orderedAnnulusDyingSupport M (orderedAnnulusCrossBonds s d R)
      (orderedAnnulusMeasuredDeathWindow M s d R label i)) false a)
    (e : GraphFKEdge V E M) (x y : GraphFKVertex V M)
    (hx : R x.1) (hy : ¬R y.1)
    (hI : (graphFKSrc s e=x ∧ graphFKDst d e=y) ∨
      (graphFKDst d e=x ∧ graphFKSrc s e=y))
    (hLabel : label x=i) :
    a e=false := by
  apply hAll
  rcases e with ⟨b,t⟩|⟨z,t⟩
  · have h : (s b=x.1 ∧ d b=y.1 ∧ t=x.2) ∨ (d b=x.1 ∧ s b=y.1 ∧ t=x.2) := by
      rcases hI with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Or.inl ⟨congrArg Prod.fst h₁,congrArg Prod.fst h₂,congrArg Prod.snd h₁⟩
      · exact Or.inr ⟨congrArg Prod.fst h₁,congrArg Prod.fst h₂,congrArg Prod.snd h₁⟩
    have hb : b ∈ orderedAnnulusCrossBonds s d R := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases h with ⟨ha,hb,_⟩|⟨ha,hb,_⟩
      · exact Or.inl ⟨ha ▸ hx,hb ▸ hy⟩
      · exact Or.inr ⟨ha ▸ hx,hb ▸ hy⟩
    have hX : orderedAnnulusCrossOrigin s d R b=x.1 ∧ t=x.2 := by
      unfold orderedAnnulusCrossOrigin
      rcases h with ⟨ha,hb,ht⟩|⟨ha,hb,ht⟩
      · exact ⟨(ite_eq_left (ha ▸ hx)).trans ha,ht⟩
      · exact ⟨(ite_eq_right (hb ▸ hy)).trans ha,ht⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨b,hb,Finset.mem_map.mpr ⟨t,?_,rfl⟩⟩
    exact (orderedAnnulusClockWindow_mem ..).mpr (by rw [hX.1,hX.2]; exact hLabel)
  · exfalso
    have h : x.1 = y.1 := by
      rcases hI with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · have hp : z=x.1 := congrArg Prod.fst h₁
        have hq : z=y.1 := congrArg Prod.fst h₂
        exact hp.symm.trans hq
      · have hp : z=x.1 := congrArg Prod.fst h₁
        have hq : z=y.1 := congrArg Prod.fst h₂
        exact hp.symm.trans hq
    exact hy (h ▸ hx)

theorem orderedAnnulusMeasuredPairEntry_disjoint (M : ℕ) (s d : E → V) (R : V → Prop)
    (label : V × Fin (M+1) → L) (i k : L) (h : i≠k) (e f : E) :
    Disjoint
      (orderedMeshBridgeCells M V e (orderedAnnulusMeasuredDeathWindow M s d R label i e))
      (orderedMeshBridgeCells M V f (orderedAnnulusMeasuredDeathWindow M s d R label k f)) := by
  by_cases he : e=f
  · subst f
    have hDis := orderedAnnulusClockWindow_disjoint M label (orderedAnnulusCrossOrigin s d R e) h
    apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp h₂
    have hu' : u=t := congrArg Prod.snd (Sum.inl.inj he)
    exact Finset.disjoint_left.mp hDis ht (hu' ▸ hu)
  · apply Finset.disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp h₂
    exact he ((congrArg Prod.fst (Sum.inl.inj hu)).symm)

variable [Fintype V]

theorem orderedAnnulusMeasuredDeath_trial (M : ℕ) (s d : E → V) (R : V → Prop)
    (label : V × Fin (M+1) → L) (i : L) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (hLen : orderedAnnulusContactLength M (orderedAnnulusCrossBonds s d R)
      (orderedAnnulusMeasuredDeathWindow M s d R label i) ≤ 1) :
    let S := orderedAnnulusDyingSupport (V:=V) M (orderedAnnulusCrossBonds s d R)
      (orderedAnnulusMeasuredDeathWindow M s d R label i)
    orderedFKUniformTrial (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _ => K) g)
      S (orderedFKAllValue S false) (Real.exp (-2*K)) :=
  orderedAnnulusDying_shortRate M s d (orderedAnnulusCrossBonds s d R)
    (orderedAnnulusMeasuredDeathWindow M s d R label i) K g hK hg hLen

theorem orderedAnnulusMeasuredDeath_kills (M : ℕ) (s d : E → V) (R : V → Prop)
    (a : GraphFKEdge V E M → Bool) (Source Front : GraphFKVertex V M → Prop)
    (hF : ∀ x, Front x → ¬R x.1) (x : GraphFKVertex V M) (hx : R x.1) :
    let S := graphFKSrc (M:=M) s
    let D := graphFKDst (M:=M) d
    let R' := fun u : GraphFKVertex V M => R u.1
    let Q := fkClusterSetoid S D (orderedAnnulusRegionMask S D R' a)
    let q := Quotient.mk Q x
    let T := orderedAnnulusDyingSupport M (orderedAnnulusCrossBonds s d R)
      (orderedAnnulusMeasuredDeathWindow M s d R (Quotient.mk Q) q)
    orderedFKAllValue T false a →
      orderedAnnulusCollapse S D R' a q ∉ orderedAnnulusActiveLabels S D a Source Front := by
  dsimp only
  intro hSuccess
  apply orderedAnnulusActiveLabels_dies _ _ _ _ Source Front x hx hF
  intro e u v hu hv hInc hConn
  exact orderedAnnulusMeasuredDeath_closed M s d R _ _ a hSuccess e u v hu hv hInc
    (Quotient.sound hConn).symm

end TFIMCKG
