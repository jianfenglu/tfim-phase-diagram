module
public import TFIMCKG.DisorderedSquareDegree
public import TFIMCKG.DisorderedLatticeCollar
public import Mathlib.Data.Int.NatAbs
/-! Unify the open-square and periodic local ball charts. The
ferromagnetic comparison always takes place in a genuine open square,
at the correct Manhattan distance from the chosen center. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

abbrev DisorderedBall {N : ℕ} (b : Boundary) (x : Site N) (r : ℕ) :=
  {y : Site N // disorderedLatticeDistance b x y≤r}

def disorderedBallCenter {N : ℕ} (b : Boundary) (x : Site N) (r : ℕ) :
    DisorderedBall b x r := ⟨x,by simp⟩

structure DisorderedOpenBallChart {N : ℕ} (b : Boundary) (x : Site N) (r : ℕ) where
  side : ℕ
  lift : DisorderedBall b x r ↪ Site side
  adjacent_iff : ∀ y z,adjacent .free (lift y) (lift z)=adjacent b y.1 z.1
  distance_center : ∀ y,
    disorderedLatticeDistance .free (lift (disorderedBallCenter b x r)) (lift y)=
      disorderedLatticeDistance b x y.1

def disorderedOpenFreeChart {N : ℕ} (x : Site N) (r : ℕ) :
    DisorderedOpenBallChart .free x r where
  side := N
  lift := ⟨Subtype.val,Subtype.val_injective⟩
  adjacent_iff _ _ := rfl
  distance_center _ := rfl

def disorderedOpenPeriodicChart {N : ℕ} [NeZero N] (x : Site N) (r : ℕ)
    (h : 2*r+3≤N) : DisorderedOpenBallChart .periodic x r := by
  let f := disorderedCenteredTorusChart h x
  let c (z : DisorderedBall .periodic x r) := (disorderedCenteredTorusChart_contains_ball h x z.val z.2).choose
  have hc (z : DisorderedBall .periodic x r) : f (c z)=z.val :=
    (disorderedCenteredTorusChart_contains_ball h x z.val z.2).choose_spec
  refine ⟨2*r+1,⟨c,?_⟩,?_,?_⟩
  · intro y z hy
    apply Subtype.ext
    rw [←hc y,←hc z,hy]
  · intro y z
    rw [←hc y,←hc z]
    exact (disorderedCenteredTorusChart_induced h x (c y) (c z)).symm
  · intro y
    have he : c (disorderedBallCenter .periodic x r)=criticalBoxCenter r := by
      apply f.injective
      exact (hc _).trans (disorderedCenteredTorusChart_center h x).symm
    change disorderedLatticeDistance .free (c (disorderedBallCenter .periodic x r)) (c y)=_
    rw [he,←disorderedCenteredTorusChart_dist_from_center h x, hc]

theorem disorderedActiveOuterCollar_card {N : ℕ} (b : Boundary) (x : Site N) (r : ℕ)
    (C : Finset (Site N))
    (hC : ∀ z∈C,disorderedLatticeDistance b x z=r+1)
    (chart : DisorderedOpenBallChart b x (r+1)) :
    C.card≤4*(r+1) := by
  -- The explicit map below avoids making a choice of representatives of the shell.
  let l : C↪Site chart.side :=
    (⟨fun z=>⟨z.val,(hC z z.2).le⟩,fun y z h=>Subtype.ext (congrArg (fun q : DisorderedBall b x (r+1)=>q.val) h)⟩ :
      C↪DisorderedBall b x (r+1)).trans chart.lift
  let c := chart.lift (disorderedBallCenter b x (r+1))
  let sub : Site chart.side↪(ℤ×ℤ) :=
    ⟨fun z=>((z.1.val:ℤ)-c.1.val,(z.2.val:ℤ)-c.2.val), by
      intro y z h
      apply Prod.ext <;> apply Fin.ext
      · have hh := congrArg Prod.fst h
        change (y.1.val:ℤ)-c.1.val=(z.1.val:ℤ)-c.1.val at hh
        omega
      · have hh := congrArg Prod.snd h
        change (y.2.val:ℤ)-c.2.val=(z.2.val:ℤ)-c.2.val at hh
        omega⟩
  let E := (Finset.univ : Finset C).map (l.trans sub)
  have hCard : E.card=C.card := by simp [E]
  rw [←hCard]
  apply disorderedLatticeCollar_card_le (r+1) (Nat.succ_pos _) E
  intro v hv
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hv
  have h := (chart.distance_center ⟨y.val,(hC y y.2).le⟩).trans (hC y y.2)
  change Nat.dist c.1.val (l y).1.val+Nat.dist c.2.val (l y).2.val=r+1 at h
  change ((l y).1.val-(c.1.val:ℤ)).natAbs+((l y).2.val-(c.2.val:ℤ)).natAbs=r+1
  have hInt (u v : ℕ) : Int.natAbs ((v:ℤ)-u)=Nat.dist u v := by
    unfold Nat.dist
    by_cases he : u≤v
    · rw [show (v:ℤ)-u=-((u:ℤ)-v) by ring,Int.natAbs_neg,
        Int.natAbs_natCast_sub_natCast_of_le he]
      omega
    · rw [Int.natAbs_natCast_sub_natCast_of_le (Nat.le_of_not_ge he)]
      omega
  rw [hInt,hInt]
  exact h

end TFIMCKG
