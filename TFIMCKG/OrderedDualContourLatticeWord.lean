module
public import TFIMCKG.OrderedDualContourWords
public import TFIMCKG.OrderedDualDistinctPrimalContour
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.FinCases

/-! Lift each of the two collapsed boundary faces at the contact column,
then use honest square-lattice increments. A simple walk cannot revisit a
collapsed face, so no unbounded choice is hidden in any direction letter. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedDualDelta (d : Fin 4) : ℤ × ℤ :=
  if d=0 then (1,0) else if d=1 then (-1,0) else if d=2 then (0,1) else (0,-1)

def orderedDualBack (d : Fin 4) : Fin 4 :=
  if d=0 then 1 else if d=1 then 0 else if d=2 then 3 else 2

def orderedDualStep (p : ℤ×ℤ) (d : Fin 4) : ℤ×ℤ :=
  (p.1+(orderedDualDelta d).1,p.2+(orderedDualDelta d).2)

theorem orderedDualStep_back (p : ℤ×ℤ) (d : Fin 4) :
    orderedDualStep (orderedDualStep p d) (orderedDualBack d)=p := by
  rcases p with ⟨x,y⟩
  fin_cases d <;> simp [orderedDualStep,orderedDualDelta,orderedDualBack] <;> omega

def orderedDualGhostCoord {W H : ℕ} (lo hi : ℤ) :
    OrderedDualRectVertex W H → ℤ×ℤ
  | .inl false => (lo,-1)
  | .inl true => (hi,H)
  | .inr (x,y) => (x.val,y.val)

theorem orderedDualGhostCoord_injective {W H : ℕ} (lo hi : ℤ) :
    Function.Injective (@orderedDualGhostCoord W H lo hi) := by
  rintro (b|⟨x,y⟩) (c|⟨u,v⟩) he
  · cases b <;> cases c <;> simp [orderedDualGhostCoord] at he ⊢
  · have hy := congrArg Prod.snd he
    cases b <;> simp [orderedDualGhostCoord] at hy <;> omega
  · have hy := congrArg Prod.snd he
    cases c <;> simp [orderedDualGhostCoord] at hy <;> omega
  · have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp [orderedDualGhostCoord] at hx hy
    exact congrArg Sum.inr (Prod.ext (Fin.ext hx) (Fin.ext hy))

theorem orderedDualInteriorForward_step {W H : ℕ} {f : ℕ→ℕ→Bool}
    {x u : Fin W} {y v : Fin H} (lo hi : ℤ)
    (h : orderedDualRectForward W H f (.inr (x,y)) (.inr (u,v))) :
    ∃ d,orderedDualStep (orderedDualGhostCoord lo hi (.inr (x,y))) d =
          orderedDualGhostCoord lo hi (.inr (u,v)) := by
  rcases h with ⟨hx,hy,_⟩|⟨hx,hy,_⟩
  · refine ⟨0,Prod.ext ?_ ?_⟩ <;> simp [orderedDualStep,orderedDualDelta,orderedDualGhostCoord] <;> omega
  · refine ⟨2,Prod.ext ?_ ?_⟩ <;> simp [orderedDualStep,orderedDualDelta,orderedDualGhostCoord] <;> omega

theorem orderedDualInterior_step {W H : ℕ} {f : ℕ→ℕ→Bool}
    {x u : Fin W} {y v : Fin H} (lo hi : ℤ)
    (h : (orderedDualRectGraph W H f).Adj (.inr (x,y)) (.inr (u,v))) :
    ∃ d,orderedDualStep (orderedDualGhostCoord lo hi (.inr (x,y))) d =
          orderedDualGhostCoord lo hi (.inr (u,v)) := by
  rcases h with h|h
  · exact orderedDualInteriorForward_step lo hi h
  · obtain ⟨d,hd⟩ := orderedDualInteriorForward_step lo hi h
    exact ⟨orderedDualBack d,by rw [←hd,orderedDualStep_back]⟩

def orderedDualRun (a : ℤ×ℤ) (direction : ℕ→Fin 4) : ℕ→ℤ×ℤ
  | 0 => a
  | n+1 => orderedDualStep (orderedDualRun a direction n) (direction n)

theorem orderedDualRun_recovers {k : ℕ} (coord : ℕ→ℤ×ℤ) (word : Fin k→Fin 4)
    (h : ∀ i : Fin k, orderedDualStep (coord i) (word i)=coord (i.val+1)) :
    ∀ n≤k,orderedDualRun (coord 0) (fun n=>if h : n<k then word ⟨n,h⟩ else 0) n=coord n := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n<k := by omega
    simp only [orderedDualRun,dif_pos hlt,ih (by omega)]
    exact h ⟨n,hlt⟩

theorem orderedDualWord_nonbacktracking {V : Type*} (G : SimpleGraph V) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (coord : V→ℤ×ℤ)
    (hInj : Function.Injective coord) (k : ℕ) (hk : p.length=k+1)
    (d : Fin (k+1)→Fin 4)
    (hStep : ∀ i : Fin (k+1),orderedDualStep (coord (p.getVert i)) (d i)=
      coord (p.getVert (i.val+1))) :
    ∀ i : Fin k,d i.succ≠orderedDualBack (d i.castSucc) := by
  intro i he
  have hs := hStep i.castSucc
  have ht := hStep i.succ
  change orderedDualStep (coord (p.getVert i.val)) (d i.castSucc)=coord (p.getVert (i.val+1)) at hs
  change orderedDualStep (coord (p.getVert (i.val+1))) (d i.succ)=coord (p.getVert (i.val+1+1)) at ht
  rw [he,←hs,orderedDualStep_back] at ht
  have hIndex := hp.getVert_injOn (by change i.val≤p.length; omega)
    (by change i.val+1+1≤p.length; have := i.isLt; omega) (hInj ht)
  omega

end TFIMCKG
