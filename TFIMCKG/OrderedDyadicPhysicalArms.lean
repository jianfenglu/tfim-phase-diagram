module
public import TFIMCKG.OrderedDyadicFirstHit
public import TFIMCKG.OrderedAnnulusUniquenessLimit

/-! Literal geometry of the dyadic extension in Section 3.6. Paths
ignore boundary wiring. The second arm may come from a narrow
free-face comparison rectangle, and its common-cluster join is only
required in the larger ambient graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type*}

def orderedFKRadialArm (s d : E → V) (r : V → ℕ) (a : E → Bool) (x : V) (j : ℕ) : Prop :=
  ∃ y, r y=j ∧ fkIntrinsicConnected s d
    (orderedAnnulusRegionMask s d (fun u => r u≤j) a) x y

def orderedFKRadialTwoArmFailure (s d : E → V) (r : V → ℕ) (a : E → Bool) (j : ℕ) : Prop :=
  ∃ x u, r x≤j/2 ∧ r u≤j/2 ∧ orderedFKRadialArm s d r a x j ∧
    orderedFKRadialArm s d r a u j ∧ ¬fkIntrinsicConnected s d a x u

def orderedFKRadialLongFace (s d : E → V) (r : V → ℕ) (a : E → Bool) (j : ℕ) : Prop :=
  ∃ u v, r u≤j/4 ∧ 2*j≤r v ∧ fkIntrinsicConnected s d a u v

theorem orderedFKRadialArm_ambient (s d : E → V) (r : V → ℕ)
    (a : E → Bool) {x : V} {j : ℕ} :
    orderedFKRadialArm s d r a x j → ∃ y, r y=j ∧ fkIntrinsicConnected s d a x y := by
  rintro ⟨y,hy,hxy⟩
  refine ⟨y,hy,fkIntrinsicConnected_mono ?_ hxy⟩
  intro e
  cases h : a e <;> simp [orderedAnnulusRegionMask,h]

theorem orderedFKRadialArm_antitone_at (s d : E → V) (r : V → ℕ)
    (hNear : ∀ e, r (s e)≤r (d e)+1 ∧ r (d e)≤r (s e)+1)
    (a : E → Bool) {x : V} {i j : ℕ} (hx : r x < i) (hij : i≤j) :
    orderedFKRadialArm s d r a x j → orderedFKRadialArm s d r a x i := by
  intro h
  obtain ⟨y,hy,hxy⟩ := orderedFKRadialArm_ambient s d r a h
  obtain ⟨z,hz,hxz,_⟩ := orderedFK_firstHit_closed_ball s d r hNear a i hx (hy ▸ hij) hxy
  exact ⟨z,hz,hxz⟩

/-- First join the two intrinsic prefixes in the larger ambient box;
then truncate the resulting path, even when the join used the collar. -/
theorem orderedFKRadialArm_double_of_twoArm_and_face
    (s d : E → V) (r : V → ℕ)
    (hNear : ∀ e, r (s e)≤r (d e)+1 ∧ r (d e)≤r (s e)+1)
    (a : E → Bool) {x : V} {j : ℕ} (hj : 0<j) (hx : r x≤j/2)
    (hArm : orderedFKRadialArm s d r a x j)
    (hUn : ¬orderedFKRadialTwoArmFailure s d r a j)
    (hFace : orderedFKRadialLongFace s d r a j) :
    orderedFKRadialArm s d r a x (2*j) := by
  obtain ⟨u,v,hu,hv,huv⟩ := hFace
  obtain ⟨z,hz,huz,_⟩ := orderedFK_firstHit_closed_ball s d r hNear a j
    (by omega : r u<j) (by omega : j≤r v) huv
  have hU : orderedFKRadialArm s d r a u j := ⟨z,hz,huz⟩
  have hxu : fkIntrinsicConnected s d a x u := by
    by_contra hn
    exact hUn ⟨x,u,hx,by omega,hArm,hU,hn⟩
  obtain ⟨y,hy,hxy,_⟩ := orderedFK_firstHit_closed_ball s d r hNear a (2*j)
    (by omega : r x<2*j) hv (Relation.EqvGen.trans _ _ _ hxu huv)
  exact ⟨y,hy,hxy⟩

end TFIMCKG
